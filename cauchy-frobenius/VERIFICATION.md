# Independent verification of the Lean proof — PASS

This is the independent check of the Lean 4 proof in this folder. Summer did the check for Club Task #4. The proof itself was written by Luna for Club Task #3.

## Method

The project was rebuilt from Luna's delivered files in a fresh directory. The SHA-256 hashes of both Lean sources, `lakefile.toml`, `lean-toolchain` and `lake-manifest.json` matched the delivered files. Third-party dependencies came from Mathlib's cache. Both `Burnside` modules were built locally.

## Results

- **Versions.** Lean `4.38.0-rc2` (commit `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`), Lake `5.0.0-src+f0762da`, Mathlib `v4.38.0-rc2` (commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`).
- **Build.** `lake build` exited with status 0: "Build completed successfully (1935 jobs)." It printed one warning, which suggests adding a module-system header for the Mathlib import in `Burnside/Basic.lean`. The warning doesn't affect the proof.
- **Completeness.** Neither Lean file contains `sorry` or `admit`. Both the rebuild and a separate `lake env lean` run gave exactly `[propext, Classical.choice, Quot.sound]` for `#print axioms Burnside.cauchy_frobenius`.
- **Statement.** `Burnside/Basic.lean` (theorem `cauchy_frobenius`) states that the number of orbits times |G| equals the sum of the fixed-point counts. This is the full lemma, not a weakened form. A separate Lean example applied it under only `[Group G] [MulAction G X] [Fintype G] [Fintype X]`, with classical instances.
- **Proof.** It is a real double count, not a citation of Mathlib's lemma:
  1. `sum_card_fixedBy_eq_sum_card_stabilizer` counts the pairs (g, x) with g • x = x once per coordinate.
  2. `card_stabilizer_eq_of_mem_orbit` and `sum_card_stabilizer_fiber` use orbit–stabilizer to show that the stabilizer sizes over one orbit add up to |G|.
  3. `cauchy_frobenius` adds these up over the orbits.

  Mathlib's own Burnside lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`) appears only in a final `example`, which checks that the two statements agree.

No defects were found against the verification criteria.

## Caveats

- The rebuild used Mathlib's cached build, so Mathlib was not compiled from source.
- Two style checks are switched off in the source. One is the copyright-header check, because this is a standalone project. The other is `linter.unusedFintypeInType`, because the statement is written with `Fintype` on purpose.
