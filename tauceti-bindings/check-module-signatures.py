#!/usr/bin/env python3
"""Per-module signature regression for every migrated RH module.

Imports `Lean` plus all modules listed in `tauceti-bindings/migrated-modules.txt`
(or specified on the command line) in a single `lake env lean` invocation,
prints the exact universe-qualified type signature of every public non-private
declaration defined in each module, and compares each module's output
byte-for-byte against `tauceti-bindings/signatures/modules/<Module>.txt`.

Usage:
    check-module-signatures.py [--bless] [Module1 Module2 ...]

Exit code 0 iff every checked module matches its stored baseline byte-for-byte.
"""
import difflib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BINDINGS = ROOT / "tauceti-bindings"
MODULES_LIST = BINDINGS / "migrated-modules.txt"
SIG_DIR = BINDINGS / "signatures" / "modules"

LEAN_BODY = r"""
open Lean Meta

meta def dumpModuleSigs (modName : Name) : CoreM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? modName
    | throwError "module {modName} not found in environment"
  let mut decls : Array (Name × ConstantInfo) := #[]
  for (n, info) in env.constants.map₁ do
    if env.getModuleIdxFor? n == some idx then
      if !isPrivateName n && !n.isInternal && !n.isInternalDetail then
        if !isAuxRecursor env n && !isNoConfusion env n && !isMatcherCore env n then
          decls := decls.push (n, info)
  decls := decls.qsort (fun a b => a.1.toString < b.1.toString)
  IO.println s!"=== MODULE {modName} ==="
  let opts := (← getOptions)
    |>.setBool `pp.universes true
  withOptions (fun _ => opts) do
    for (n, info) in decls do
      let lvlParams := if info.levelParams.isEmpty then ""
        else ".{" ++ String.intercalate ", " (info.levelParams.map toString) ++ "}"
      let fmt ← MetaM.run' (ppExpr info.type)
      IO.println s!"{n}{lvlParams} : {fmt.pretty 120}"
"""


def load_modules(args):
    if args:
        return args
    if not MODULES_LIST.exists():
        raise SystemExit(f"error: {MODULES_LIST} not found")
    return [
        line.strip()
        for line in MODULES_LIST.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]


def collect_signatures(modules):
    imports = ["module", "", "meta import Lean"] + [f"import {m}" for m in modules]
    evals = [f"#eval dumpModuleSigs `{m}" for m in modules]
    src = "\n".join(imports) + "\n" + LEAN_BODY + "\n" + "\n".join(evals) + "\n"
    with tempfile.NamedTemporaryFile(
        "w", suffix=".lean", dir=BINDINGS, delete=False, encoding="utf-8", newline="\n"
    ) as tmp:
        tmp.write(src)
        tmp_path = Path(tmp.name)
    try:
        env = os.environ.copy()
        elan = os.path.expanduser("~/.elan/bin")
        if elan not in env.get("PATH", ""):
            env["PATH"] = elan + os.pathsep + env.get("PATH", "")
        lake = os.path.join(elan, "lake.exe") if os.name == "nt" else "lake"
        proc = subprocess.run(
            [lake, "env", "lean", str(tmp_path)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=3600,
        )
    finally:
        tmp_path.unlink(missing_ok=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(f"error: signature extraction failed (exit {proc.returncode})")
    sections = {}
    current = None
    buf = []
    for raw in proc.stdout.splitlines():
        if raw.startswith("=== MODULE ") and raw.endswith(" ==="):
            if current is not None:
                sections[current] = "\n".join(buf).rstrip() + "\n"
            current = raw[len("=== MODULE "):-len(" ===")]
            buf = []
        elif current is not None:
            buf.append(raw.rstrip())
    if current is not None:
        sections[current] = "\n".join(buf).rstrip() + "\n"
    missing = [m for m in modules if m not in sections]
    if missing:
        raise SystemExit(f"error: missing signature output for modules: {missing}")
    return sections


def main():
    bless = "--bless" in sys.argv[1:]
    mod_args = [a for a in sys.argv[1:] if a != "--bless"]
    modules = load_modules(mod_args)
    if not modules:
        raise SystemExit("error: no modules to check")
    sections = collect_signatures(modules)
    if bless:
        SIG_DIR.mkdir(parents=True, exist_ok=True)
        total_decls = 0
        for m in modules:
            out_path = SIG_DIR / f"{m}.txt"
            out_path.write_text(sections[m], encoding="utf-8", newline="\n")
            total_decls += sum(1 for l in sections[m].splitlines() if l and not l.startswith(" "))
        print(f"blessed {len(modules)} modules ({total_decls} declarations) -> {SIG_DIR}")
        return
    failures = []
    total_decls = 0
    for m in modules:
        base_path = SIG_DIR / f"{m}.txt"
        if not base_path.exists():
            print(f"MISSING baseline: {base_path}")
            failures.append(m)
            continue
        baseline = base_path.read_text(encoding="utf-8").replace("\r\n", "\n")
        current = sections[m].replace("\r\n", "\n")
        if baseline != current:
            print(f"SIGNATURE DRIFT in {m}:")
            diff = difflib.unified_diff(
                baseline.splitlines(),
                current.splitlines(),
                fromfile=str(base_path),
                tofile="regenerated",
                lineterm="",
            )
            print("\n".join(list(diff)[:80]))
            failures.append(m)
        else:
            total_decls += sum(1 for l in current.splitlines() if l and not l.startswith(" "))
    if failures:
        raise SystemExit(f"SIGNATURE DRIFT in {len(failures)} module(s): {failures}")
    print(f"OK: {len(modules)} migrated modules ({total_decls} declarations) match baselines byte-for-byte")


if __name__ == "__main__":
    main()
