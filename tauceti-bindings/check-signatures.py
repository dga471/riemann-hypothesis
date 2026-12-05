#!/usr/bin/env python3
"""Signature check for Tier-1 binding files.

For a binding file tauceti-bindings/<Pillar>.lean, extract the surface
declarations it provides (namespace-aware), append `#check @<name>` lines
to a scratch copy, compile it with `lake env lean`, and capture the printed
signatures. Compare against the stored baseline
tauceti-bindings/signatures/<Pillar>.txt (or write it with --bless).

Usage:
    check-signatures.py <Pillar> [--bless]

Exit code 0 iff the regenerated signatures match the baseline exactly.
The baseline must only be re-blessed deliberately: a signature change is
either target drift (upstream moved the statement) or a binding error,
and the diff is the evidence. Investigate before blessing.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BINDINGS = ROOT / "tauceti-bindings"

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?"
    r"(theorem|lemma|def|instance|structure|abbrev)\s+([A-Za-z0-9_'.]+)"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
END_RE = re.compile(r"^end(?:\s|$)")


def extract_declarations(path: Path):
    """Return fully-qualified names of declarations in the file, in order."""
    names = []
    ns_stack = []
    for line in path.read_text().splitlines():
        m = NS_RE.match(line)
        if m:
            ns_stack.append(m.group(1))
            continue
        if END_RE.match(line) and ns_stack:
            ns_stack.pop()
            continue
        m = DECL_RE.match(line)
        if m:
            name = m.group(2)
            if ns_stack and not name.startswith("."):
                name = ".".join(ns_stack) + "." + name
            names.append(name)
    return names


def signatures_for(binding: Path, names):
    """Compile binding + #check lines; return {name: signature text}."""
    check_lines = "\n".join(f"#check @{n}" for n in names)
    scratch = binding.read_text() + "\n" + check_lines + "\n"
    with tempfile.NamedTemporaryFile(
        "w", suffix=".lean", dir=BINDINGS, delete=False
    ) as tmp:
        tmp.write(scratch)
        tmp_path = Path(tmp.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=ROOT, capture_output=True, text=True, timeout=3600,
        )
    finally:
        tmp_path.unlink(missing_ok=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(f"error: binding file {binding} failed to compile")
    # #check output: blocks starting with the declaration name, possibly
    # wrapped; reassemble by splitting on lines that start a known name.
    out = {}
    current = None
    for raw in proc.stdout.splitlines():
        line = raw.rstrip()
        hit = None
        for n in names:
            if line.startswith(n + " ") or line.startswith(n + ":") \
                    or line.startswith("@" + n + " ") or line.startswith("@" + n + ":"):
                hit = n
                break
        if hit:
            current = hit
            out[current] = line[1:] if line.startswith("@") else line
        elif current and line.strip():
            out[current] += "\n" + line
    return out


def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    pillar = sys.argv[1]
    bless = "--bless" in sys.argv[2:]
    binding = BINDINGS / f"{pillar}.lean"
    baseline_path = BINDINGS / "signatures" / f"{pillar}.txt"
    names = extract_declarations(binding)
    if not names:
        raise SystemExit(f"error: no declarations found in {binding}")
    sigs = signatures_for(binding, names)
    missing = [n for n in names if n not in sigs]
    if missing:
        raise SystemExit(f"error: no #check output for: {missing}")
    rendered = "".join(f"{n}\n{sigs[n]}\n\n" for n in names)
    if bless:
        baseline_path.parent.mkdir(parents=True, exist_ok=True)
        baseline_path.write_text(rendered)
        print(f"blessed {len(names)} signatures -> {baseline_path}")
        return
    if not baseline_path.exists():
        raise SystemExit(
            f"error: no baseline at {baseline_path}; run with --bless once, "
            "after verifying the signatures against the original tree"
        )
    baseline = baseline_path.read_text()
    if baseline == rendered:
        print(f"OK: {len(names)} signatures match baseline for {pillar}")
        return
    import difflib
    diff = difflib.unified_diff(
        baseline.splitlines(), rendered.splitlines(),
        fromfile=str(baseline_path), tofile="regenerated", lineterm="",
    )
    print("\n".join(diff))
    raise SystemExit(f"SIGNATURE DRIFT in {pillar} (see diff above)")


if __name__ == "__main__":
    main()
