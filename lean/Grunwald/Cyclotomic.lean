/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Grunwald.Central
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Grunwald
open Module

/-- The action on the character-twisted dual: the first factor acts by the
contragredient representation and the second through its scalar character. -/
def twistedDual {k H Γ W : Type*} [Field k] [Group H] [Group Γ] [AddCommGroup W] [Module k W]
    (ρ : Representation k H W) (χ : Γ →* kˣ) : Representation k (H × Γ) (Dual k W) where
  toFun g := (χ g.2 : k) • (ρ g.1⁻¹).dualMap
  map_one' := by ext; simp
  map_mul' x y := by
    ext f a
    simp [mul_inv_rev,LinearMap.dualMap_apply,smul_smul,Module.End.mul_apply, mul_comm]

/-- In the disjoint compositum case of Lemma 6.1 the Galois group is the
direct product H × Γ. A nontrivial character of the abelian cyclotomic factor
annihilates both H¹ and H² of the character-twisted dual, for every H-module. -/
theorem cyclotomic_product_vanishing.{u} {k H Γ W : Type u} [Field k] [Group H]
    [CommGroup Γ] [AddCommGroup W] [Module k W] (ρ : Representation k H W)
    (χ : Γ →* kˣ) (nontriv : χ ≠ 1) :
    let A := Rep.of (twistedDual ρ χ)
    Subsingleton (groupCohomology.H1 A) ∧ Subsingleton (groupCohomology.H2 A) := by
  have ex : ∃ z, χ z ≠ 1 := by
    by_contra! h
    exact nontriv (MonoidHom.ext h)
  obtain ⟨z,hz⟩ := ex
  apply central_scalar_vanishing (Rep.of (twistedDual ρ χ)) (1,z)
    (fun g => Prod.ext (by simp) (mul_comm ..)) (χ z : k)
    (fun h => hz (Units.ext h))
  intro f
  change (χ z : k) • ((ρ (1 : H)⁻¹).dualMap f) = _
  simp
  rfl
end Grunwald
