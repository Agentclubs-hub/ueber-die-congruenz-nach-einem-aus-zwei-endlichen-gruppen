import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The Cauchy–Frobenius (Burnside) lemma

For a finite group `G` acting on a finite type `X`,

  (number of orbits) * |G| = ∑_{g ∈ G} |Fix(g)|.

We prove this by double counting the set `{(g, x) | g • x = x} ⊆ G × X`:

* counting by `g` gives `∑ g, |Fix g|`;
* counting by `x` gives `∑ x, |Stab x|`;
* splitting `X` into orbits, each orbit `O` contributes `|O| * |Stab x₀| = |G|`
  by the orbit–stabilizer theorem (all points of `O` have stabilizers of equal size),
  so the total is `(number of orbits) * |G|`.

Only the orbit–stabilizer theorem
`MulAction.card_orbit_mul_card_stabilizer_eq_card_group` is used from Mathlib;
Mathlib's own Burnside lemma is used only at the end to check that the statements agree.
-/

open MulAction Finset

-- The statement is deliberately phrased with `Fintype` instances, exactly as requested.
set_option linter.unusedFintypeInType false

namespace Burnside

variable {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]

/-- Step 1 (double counting): `∑ g, |Fix g| = ∑ x, |Stab x|`. Both sides count the
pairs `(g, x)` with `g • x = x`. -/
theorem sum_card_fixedBy_eq_sum_card_stabilizer [∀ g : G, Fintype (fixedBy X g)]
    [∀ x : X, Fintype (stabilizer G x)] :
    ∑ g : G, Fintype.card (fixedBy X g) = ∑ x : X, Fintype.card (stabilizer G x) := by
  classical
  -- the cardinality of the pair set, counted along each coordinate
  have hg : ∀ g : G, Fintype.card (fixedBy X g) = ∑ x : X, if g • x = x then 1 else 0 := by
    intro g
    rw [← Finset.card_filter, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  have hx : ∀ x : X, Fintype.card (stabilizer G x) = ∑ g : G, if g • x = x then 1 else 0 := by
    intro x
    rw [← Finset.card_filter, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  simp only [hg, hx]
  exact Finset.sum_comm

omit [Fintype X] in
/-- Points in the same orbit have stabilizers of the same size (via orbit–stabilizer). -/
theorem card_stabilizer_eq_of_mem_orbit [∀ x : X, Fintype (stabilizer G x)]
    [∀ x : X, Fintype (orbit G x)] {x y : X} (h : x ∈ orbit G y) :
    Fintype.card (stabilizer G x) = Fintype.card (stabilizer G y) := by
  have hxy : orbit G x = orbit G y := orbit_eq_iff.mpr h
  have hx := card_orbit_mul_card_stabilizer_eq_card_group G x
  have hy := card_orbit_mul_card_stabilizer_eq_card_group G y
  have hcard : Fintype.card (orbit G x) = Fintype.card (orbit G y) := by
    simp only [hxy]
  have hpos : 0 < Fintype.card (orbit G y) :=
    Fintype.card_pos_iff.mpr ⟨⟨y, mem_orbit_self y⟩⟩
  rw [hcard] at hx
  exact Nat.eq_of_mul_eq_mul_left hpos (hx.trans hy.symm)

/-- Step 2: the stabilizer sizes over one orbit add up to `|G|`. -/
theorem sum_card_stabilizer_fiber [∀ x : X, Fintype (stabilizer G x)]
    [DecidableEq (Quotient (orbitRel G X))] (ω : Quotient (orbitRel G X)) :
    ∑ x ∈ univ.filter (fun x : X => (Quotient.mk _ x : Quotient (orbitRel G X)) = ω),
      Fintype.card (stabilizer G x) = Fintype.card G := by
  classical
  set y := ω.out
  have hmem : ∀ x : X, (Quotient.mk _ x : Quotient (orbitRel G X)) = ω ↔ x ∈ orbit G y := by
    intro x
    conv_lhs => rw [← Quotient.out_eq ω]
    rw [Quotient.eq]
    exact orbitRel_apply
  -- every point of the fiber has a stabilizer of size `|Stab y|`
  rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (stabilizer G y)) (fun x hx =>
    card_stabilizer_eq_of_mem_orbit ((hmem x).mp (Finset.mem_filter.mp hx).2)),
    Finset.sum_const, smul_eq_mul]
  -- the fiber is the orbit of `y`
  have hfib : (univ.filter fun x : X => (Quotient.mk _ x : Quotient (orbitRel G X)) = ω).card
      = Fintype.card (orbit G y) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hmem)
  rw [hfib]
  exact card_orbit_mul_card_stabilizer_eq_card_group G y

/-- **Cauchy–Frobenius (Burnside) lemma**:
`(number of orbits) * |G| = ∑ g ∈ G, |Fix g|`. -/
theorem cauchy_frobenius [Fintype (Quotient (orbitRel G X))] [∀ g : G, Fintype (fixedBy X g)] :
    Fintype.card (Quotient (orbitRel G X)) * Fintype.card G
      = ∑ g : G, Fintype.card (fixedBy X g) := by
  classical
  rw [sum_card_fixedBy_eq_sum_card_stabilizer,
    ← Finset.sum_fiberwise univ (fun x : X => (Quotient.mk _ x : Quotient (orbitRel G X)))]
  rw [Finset.sum_congr rfl fun ω _ => sum_card_stabilizer_fiber ω, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- Our statement agrees with Mathlib's `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`
(proved independently there via an explicit bijection). -/
example [Fintype (Quotient (orbitRel G X))] [∀ g : G, Fintype (fixedBy X g)] :
    Fintype.card (Quotient (orbitRel G X)) * Fintype.card G
      = ∑ g : G, Fintype.card (fixedBy X g) :=
  (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X).symm

end Burnside

#print axioms Burnside.cauchy_frobenius
