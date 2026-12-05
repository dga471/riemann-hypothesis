# migration/tauceti — branch README

This branch is the staging ground of the RH→TauCeti compile-test campaign:
the RH proof (fork of leanprover-community/riemann-hypothesis) with its
pillars replaced, cumulatively, by TauCeti counterparts, so that the branch
always represents "the RH proof as far as it has been verified to stand on
TauCeti". Replacements are measurement, not migration: the product is
per-pillar verdicts and a classified gap list. Upstream's proof text is the
fixed target; statement drift must show up as a diff or a failed binding.

## TauCeti pin

- **Pin: `1fb0789b2d6f20cffded6f99a9f4739c45dbb791`** (package `TauCeti` in
  `lake-manifest.json`), as carried by upstream `main` at seeding time.
  Verified 2026-12-05 against upstream main `809443d6de9` and against the
  pilot base `b5e4077b` — the pin is identical in both.
- Policy: always test at the pin upstream carries. A pin bump triggers a
  full Tier-1 binding regression (below) plus a cumulative cone rebuild.

## Replacement log

| # | Pillar | Commit | Verdict |
|---|--------|--------|---------|
| 1 | Lib/Analytic (14-declaration surface) | `d45075485f6` | REPLACED-WITH-GAPS — cone green (28,907 jobs in the pilot); carried RH-side in the adapter: `IsPolar`, `isPolar_of_tendsto` (retained, no counterpart), the totient bound (ported), helper `abs_sub_le_of_unit_steps` (ported). One defeq-instance divergence bridged (`LSeriesHasSum_mul_vonMangoldt`). |

Seeded 2026-12-05 (Phase 0). The seeded files are byte-identical to the
build-verified pilot tree (`~/survey-tc-refactor/rh-testrefactor`,
snapshot branch `snapshot/analytic-migration-20261205`); upstream drift in
`Primes.lean`/`QuadraticTwist.lean` between the pilot base and current
upstream main lay entirely inside content the replacement deletes, and the
seeded branch is re-verified by a full cone build.

## Tier-1 bindings (this directory)

One file per pillar: it restates the pillar's exported surface with exact
original signatures and discharges each item from TauCeti at the pin.
Items that cannot be discharged are gap-list entries, not proofs.

- `Analytic.lean` — derived from `src/Lib/Analytic/Adapter.lean` (the
  worked template); the RH-side base definition `New.entireL` is restated
  verbatim from `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean`.
- `signatures/<Pillar>.txt` — `#check` signature baselines. The Analytic
  baseline's provenance: the pilot verified these signatures identical to
  the original tree's (13/13 by `#check` diff, plus `IsPolar.landau`
  signature-checked in the adapter); the stored file is generated from the
  seeded adapter/binding with `check-signatures.py --bless`.
- `check-signatures.py` — regenerates the binding's signatures and diffs
  them against the stored baseline.
- `run-regression.sh` — compiles every binding file (`lake env lean`);
  run on every pin bump and with the weekly upstream sync.

Bindings live outside `src/`: they are not part of the proof, never enter
its import graph, and the CACHE.md spine rule is untouched.

## Maintenance

- Weekly merge of upstream `main` into this branch. Conflicts where
  upstream edits an already-replaced pillar are information (target
  drift): re-run that pillar's bindings against the new upstream text;
  never silently discard either side.
- Nightly full-cone build of this branch (off-peak, nice'd) is the
  campaign's smoke alarm.
- The parked branch `perf/mmvdvmall-exact-kern` is not part of this
  campaign and is preserved untouched.
