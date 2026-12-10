/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic

@[expose] public section
noncomputable section
open groupCohomology
namespace Grunwald

/-- A central element acting through a nonidentity scalar kills both low-degree
cohomology groups. This gives the group-theoretic cyclotomic vanishing mechanism
in Lemma 6.1; it also applies to the obstruction group in degree two. -/
theorem central_scalar_vanishing.{u} {k G : Type u} [Field k] [Group G]
    (A : Rep.{u} k G) (z : G) (central : ∀ g, z*g = g*z)
    (s : k) (hs : s ≠ 1) (scalar : ∀ a : A, A.ρ z a = s • a) :
    Subsingleton (groupCohomology.H1 A) ∧ Subsingleton (groupCohomology.H2 A) := by
  have neq : s-1 ≠ 0 := sub_ne_zero.mpr hs
  constructor
  · apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨f,rfl⟩ := (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance a
    rw [H1π_eq_zero_iff]
    refine ⟨(s-1)⁻¹ • f z, ?_⟩
    funext g
    change A.ρ g ((s-1)⁻¹ • f z) - (s-1)⁻¹ • f z = f g
    have coc (g h : G) : f (g*h) = A.ρ g (f h)+f g := (mem_cocycles₁_iff _).mp f.property g h
    have h : (s-1) • f g = A.ρ g (f z) - f z := by
      rw [sub_smul, one_smul, ← scalar]
      have h1 := coc z g
      rw [central] at h1
      have h2 := coc g z
      exact sub_eq_sub_iff_add_eq_add.mpr (h1.symm.trans h2)
    rw [map_smul, ← smul_sub, ← h, inv_smul_smul₀ neq]
  · apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨f,rfl⟩ := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance a
    rw [H2π_eq_zero_iff]
    let b (g : G) := f (z,g)-f (g,z)
    refine ⟨fun g => (s-1)⁻¹ • b g, ?_⟩
    funext gh
    obtain ⟨g,h⟩ := gh
    change A.ρ g ((s-1)⁻¹ • b h) - (s-1)⁻¹ • b (g*h) + (s-1)⁻¹ • b g = f (g,h)
    rw [map_smul, ← smul_sub, ← smul_add]
    suffices A.ρ g (b h) - b (g*h) + b g = (s-1) • f (g,h) by rw [this,inv_smul_smul₀ neq]
    have coc (a b c : G) : A.ρ a (f (b,c)) - f (a*b,c) + f (a,b*c) - f (a,b) = 0 :=
      (mem_cocycles₂_def (A := A) _).mp f.property a b c
    have h1 := coc z g h
    have h2 := coc g z h
    have h3 := coc g h z
    rw [scalar,central g] at h1
    rw [central h] at h2
    simp only [b,map_sub,sub_smul,one_smul]
    linear_combination (norm := abel) h2 - h3 - h1

end Grunwald
