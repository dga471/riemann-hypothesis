#!/bin/bash
# Tier-1 binding regression: compile every binding file against TauCeti at
# the pin this branch carries. Run on every pin bump and with the weekly
# upstream sync. A failure is a drift alarm naming a pillar and a statement.
#
# Prerequisite: dependencies fetched/built in this tree (the documented
# route is `lake exe cache get`; see CACHE.md). Bindings import TauCeti
# only (plus restated RH-side base definitions), so once TauCeti's oleans
# exist this is cheap.
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.." || exit 1
fail=0
for f in tauceti-bindings/*.lean; do
  [ -e "$f" ] || continue
  echo "== $f"
  if nice -n 10 lake env lean "$f"; then
    echo "PASS $f"
  else
    echo "FAIL $f"
    fail=1
  fi
done
echo "== per-module signatures (tauceti-bindings/check-module-signatures.py)"
PY=python
command -v python >/dev/null 2>&1 || PY=python3
if "$PY" tauceti-bindings/check-module-signatures.py; then
  echo "PASS module-signatures"
else
  echo "FAIL module-signatures"
  fail=1
fi
exit $fail
