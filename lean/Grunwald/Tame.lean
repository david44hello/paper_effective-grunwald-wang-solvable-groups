/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic

@[expose] public section
namespace Grunwald

/-- Inertia (false) and Frobenius (true), with the tame conjugation relation. -/
def tameRelations (q : ℕ) : Set (FreeGroup Bool) :=
  {FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
    (FreeGroup.of false ^ q)⁻¹}

/-- The group-presentation step of Lemma 7.1. A homomorphism with image in
a specified cyclic subgroup lifts through a surjection, with cyclic image. -/
theorem lift_tame_cyclic {G H : Type*} [Group G] [Group H]
    (π : G →* H) (hπ : Function.Surjective π) (q : ℕ)
    (hq : q ≡ 1 [MOD Monoid.exponent G])
    (ψ : PresentedGroup (tameRelations q) →* H)
    (c : H) (hc : ψ.range ≤ Subgroup.zpowers c) :
    ∃ (g : G) (φ : PresentedGroup (tameRelations q) →* G),
      π g = c ∧ π.comp φ = ψ ∧ φ.range ≤ Subgroup.zpowers g := by
  classical
  obtain ⟨g, hg⟩ := hπ c
  have hpow (i : Bool) : ∃ a : ℤ, c ^ a = ψ (PresentedGroup.of i) :=
    hc ⟨PresentedGroup.of i, rfl⟩
  choose a ha using hpow
  let f (i : Bool) : Subgroup.zpowers g :=
    ⟨g ^ a i, Subgroup.zpow_mem_zpowers ..⟩
  have rel (r) (hr : r ∈ tameRelations q) : FreeGroup.lift f r = 1 := by
    obtain rfl := Set.mem_singleton_iff.mp hr
    have hfix : (f false : G) ^ q = (f false : G) := by
      simpa using pow_eq_pow_of_modEq hq (Monoid.pow_exponent_eq_one (f false : G))
    apply Subtype.ext
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Subgroup.coe_mul,
      Subgroup.coe_inv, Subgroup.coe_pow, OneMemClass.coe_one, hfix]
    change g ^ a true * g ^ a false * (g ^ a true)⁻¹ * (g ^ a false)⁻¹ = 1
    rw [((Commute.refl g).zpow_zpow (a true) (a false)).eq]
    group
  let φ := (Subgroup.zpowers g).subtype.comp (PresentedGroup.toGroup rel)
  refine ⟨g, φ, hg, PresentedGroup.ext (fun i => ?_), ?_⟩
  · change π ((PresentedGroup.toGroup rel (PresentedGroup.of i) : Subgroup.zpowers g) : G) = _
    rw [PresentedGroup.toGroup.of]
    change π (g ^ a i) = _
    rw [map_zpow, hg, ha]
  · rintro _ ⟨x, rfl⟩
    exact (PresentedGroup.toGroup rel x).property
end Grunwald
