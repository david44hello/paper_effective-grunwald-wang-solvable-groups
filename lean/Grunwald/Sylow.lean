/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

@[expose] public section
noncomputable section
open groupCohomology
namespace Grunwald

private lemma average_principal.{u} {k G : Type u} [Field k] [Group G] [Finite G] (A : Rep.{u} k G)
    (f : cocycles₁ A) (P : Subgroup G) (punit : (P.index : k) ≠ 0) (a : A)
    (ha : ∀ x ∈ P, f x = A.ρ x a - a) : ∃ b : A, ∀ x, f x = A.ρ x b - b := by
  classical
  let := Fintype.ofFinite (G ⧸ P)
  have coc (g h : G) : f (g*h) = A.ρ g (f h) + f g := (mem_cocycles₁_iff _).mp f.property g h
  let orbit (g : G) := A.ρ g a - f g
  have act (g h : G) : orbit (g*h) = A.ρ g (orbit h) - f g := by
    simp only [orbit,coc,map_mul,Module.End.mul_apply,map_sub]
    abel
  let v : G ⧸ P → A := Quotient.lift orbit (fun x y h => by
    have he := ha (x⁻¹*y) (QuotientGroup.leftRel_apply.mp h)
    have hx : orbit (x⁻¹*y) = a := by unfold orbit; rw [he]; abel
    rw [← show x*(x⁻¹*y) = y from mul_inv_cancel_left x y, act, hx])
  have move (g : G) (x : G ⧸ P) : v (g • x) = A.ρ g (v x) - f g := by
    induction x using Quotient.inductionOn with
    | h h => exact act g h
  let b := ∑ x, v x
  have sum (g : G) : b = A.ρ g b - P.index • f g := by
    calc
      b = ∑ x, v (g • x) := (Equiv.sum_comp (MulAction.toPerm g) v).symm
      _ = _ := by
        simp_rw [move]
        rw [Finset.sum_sub_distrib, ← map_sum, Finset.sum_const,Finset.card_univ]
        change _ = _ - Nat.card (G ⧸ P) • _
        rw [Nat.card_eq_fintype_card]
  refine ⟨(P.index : k)⁻¹ • b, fun g => ?_⟩
  have eq : (P.index : k) • f g = A.ρ g b - b := by
    rw [Nat.cast_smul_eq_nsmul]
    linear_combination (norm := abel) sum g
  rw [map_smul, ← smul_sub, ← eq, inv_smul_smul₀ punit]

/-- A single generator of a cyclic Sylow p-subgroup detects the zero class in
H¹ for every representation over F_p. This proves the cyclic-Sylow obstruction
vanishing criterion used in Remark 4.4 and its decomposition-group version. -/
theorem cyclic_sylow_detection.{u} {p : ℕ} [Fact p.Prime] {k G : Type u}
    [Field k] [CharP k p] [Group G] [Finite G] (A : Rep.{u} k G) (f : cocycles₁ A)
    (P : Sylow p G) (t : P) (gen : ∀ x : P, x ∈ Subgroup.zpowers t) :
    H1π A f = 0 ↔ ∃ a : A, f (t : G) = A.ρ (t : G) a - a := by
  classical
  rw [H1π_eq_zero_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(congrFun ha (t : G)).symm⟩
  · rintro ⟨a,hat⟩
    have coc (g h : G) : f (g*h) = A.ρ g (f h) + f g := (mem_cocycles₁_iff _).mp f.property g h
    let S : Subgroup G := {
      carrier := {g | f g = A.ρ g a-a}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        change f g = _ at hg
        change f h = _ at hh
        change f (g*h) = _
        rw [coc,hg,hh,map_sub,map_mul,Module.End.mul_apply]
        abel
      inv_mem' := by
        intro g hg
        change f g = _ at hg
        change f g⁻¹ = _
        have h := coc g⁻¹ g
        rw [inv_mul_cancel,cocycles₁_map_one,hg,map_sub, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,map_one,Module.End.one_apply] at h
        linear_combination (norm := abel) -h }
    have hp' : ((P : Subgroup G).index : k) ≠ 0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff k p]
      exact P.not_dvd_index
    obtain ⟨b,hb⟩ := average_principal A f P hp' a (fun g hg => by
      obtain ⟨n,hn⟩ := gen ⟨g,hg⟩
      have heq : (t:G)^n = g := congrArg Subtype.val hn
      exact heq ▸ S.zpow_mem (show (t:G) ∈ S from hat) n)
    exact ⟨b,funext fun g => (hb g).symm⟩
end Grunwald
