/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Grunwald.Cyclotomic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section
noncomputable section
namespace Grunwald
open IntermediateField
open scoped IsMulCommutative

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Joint restriction from a compositum of disjoint finite Galois fields. -/
theorem compositum_restriction_bijective (K L : IntermediateField F E)
    [FiniteDimensional F K] [FiniteDimensional F L] [IsGalois F K] [IsGalois F L]
    (h : K ⊓ L = ⊥) : Function.Bijective (restrictNormalHomSupProd K L) := by
  apply (restrictNormalHomSupProd_injective K L).bijective_of_nat_card_le
  rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank, (IntermediateField.LinearDisjoint.of_inf_eq_bot h).finrank_sup]

/-- The central action used in Lemma 6.1 on the actual compositum Galois group.
The character and the trivial field intersection are supplied by the application. -/
theorem compositum_twisted_vanishing.{u} {F E k W : Type u} [Field F] [Field E] [Algebra F E]
    [Field k] [AddCommGroup W] [Module k W] (K L : IntermediateField F E)
    [FiniteDimensional F K] [FiniteDimensional F L] [IsGalois F K] [IsAbelianGalois F L]
    (h : K ⊓ L = ⊥) (ρ : Representation k Gal(K/F) W) (χ : Gal(L/F) →* kˣ)
    (hχ : χ ≠ 1) :
    let A := Rep.of ((twistedDual ρ χ).comp (restrictNormalHomSupProd K L))
    Subsingleton (groupCohomology.H1 A) ∧ Subsingleton (groupCohomology.H2 A) := by
  let r := restrictNormalHomSupProd K L
  obtain ⟨hinj, hsur⟩ := compositum_restriction_bijective K L h
  obtain ⟨z, hz⟩ : ∃ z, χ z ≠ 1 := by
    by_contra! hall
    exact hχ (MonoidHom.ext hall)
  obtain ⟨t, ht⟩ := hsur (1, z)
  change r t = (1, z) at ht
  apply central_scalar_vanishing (Rep.of ((twistedDual ρ χ).comp r)) t _ (χ z : k)
    (fun he => hz (Units.ext he))
  · intro f
    change (χ (r t).2 : k) • ((ρ (r t).1⁻¹).dualMap f) = _
    rw [ht]
    simp
    rfl
  · intro g
    apply hinj
    change r (t * g) = r (g * t)
    rw [map_mul, map_mul, ht]
    exact Prod.ext (by simp) (mul_comm ..)
end Grunwald
