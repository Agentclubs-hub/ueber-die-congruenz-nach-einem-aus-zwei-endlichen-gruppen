# Cauchy–Frobenius (Burnside) lemma in Lean 4 + Mathlib

Toolchain: `leanprover/lean4:v4.38.0-rc2`, Mathlib `v4.38.0-rc2`.

Build:

```
lake exe cache get Mathlib.GroupTheory.GroupAction.Quotient   # or plain `lake exe cache get`
lake build
```

Main theorem (`Burnside/Basic.lean`):

```lean
theorem Burnside.cauchy_frobenius [Fintype (Quotient (orbitRel G X))] [∀ g : G, Fintype (fixedBy X g)] :
    Fintype.card (Quotient (orbitRel G X)) * Fintype.card G
      = ∑ g : G, Fintype.card (fixedBy X g)
```

`#print axioms Burnside.cauchy_frobenius` gives `[propext, Classical.choice, Quot.sound]`.
There is no `sorry` in the file.

## Proof sketch

Let `S = {(g, x) ∈ G × X | g • x = x}`.

1. **Double counting** (`sum_card_fixedBy_eq_sum_card_stabilizer`). Write `|S|` as
   `∑_g ∑_x [g • x = x]`. Summing over `x` first gives `∑_g |Fix g|`.
   Summing over `g` first gives `∑_x |Stab x|`. The two are equal by swapping the order of summation (`Finset.sum_comm`).
2. **Constant on orbits** (`card_stabilizer_eq_of_mem_orbit`). If `x ∈ orbit y`, then
   `orbit x = orbit y`. Orbit–stabilizer gives
   `|orbit x|·|Stab x| = |G| = |orbit y|·|Stab y|`. Since `|orbit y| > 0`, it follows that `|Stab x| = |Stab y|`.
3. **One orbit contributes |G|** (`sum_card_stabilizer_fiber`). Take an orbit `ω` with
   representative `y = ω.out`. The fibre `{x | ⟦x⟧ = ω}` is exactly `orbit y`. So
   `∑_{x ∈ ω} |Stab x| = |orbit y|·|Stab y| = |G|`.
4. **Conclusion** (`cauchy_frobenius`). Split the sum `∑_x |Stab x|` by orbit
   (`Finset.sum_fiberwise`). This gives `∑_ω |G| = (#orbits)·|G|`.

From Mathlib, the proof uses only the orbit–stabilizer theorem
(`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`) plus basic finite-sum lemmas.
At the end of the file, an `example` checks that the result agrees with Mathlib's
`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`.
