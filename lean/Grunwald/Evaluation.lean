/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Grunwald
open Module LinearMap

/-- The pure-evaluation obstruction reduction from Theorem 6.4, Step 2.
A functional factors through restriction exactly when it is a sum of at most
min(dim V,dim W) scalar evaluations. Zero summands may be omitted when
choosing the Frobenius conditions. -/
theorem evaluation_compression.{u,v,w,z} {k : Type u} [Field k] {V : Type v} {W : Type w}
    {X : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup X] [Module k X]
    (res : X →ₗ[k] V →ₗ[k] W) (ell : Dual k X) :
    (∀ x, res x = 0 → ell x = 0) ↔
      ∃ (γ : Fin (min (finrank k V) (finrank k W)) → V)
        (a : Fin (min (finrank k V) (finrank k W)) → Dual k W),
        ∀ x, ell x = ∑ i, a i (res x (γ i)) := by
  classical
  constructor
  · intro h
    have hr : ell ∈ LinearMap.range res.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact h
    obtain ⟨F,hF⟩ := hr
    have factor (x : X) : ell x = F (res x) := (congrFun (congrArg DFunLike.coe hF) x).symm
    let sr : Dual k V →ₗ[k] W →ₗ[k] V →ₗ[k] W := LinearMap.smulRightₗ
    rcases le_total (finrank k V) (finrank k W) with hdim | hdim
    · rw [min_eq_left hdim]
      let b := finBasis k V
      let a := fun i => F.comp (sr (b.coord i))
      refine ⟨b,a,fun x => ?_⟩
      have expand : ∑ i, (b.coord i).smulRight (res x (b i)) = res x := by
        ext v
        simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]
      calc
        ell x = F (res x) := factor x
        _ = ∑ i, F ((b.coord i).smulRight (res x (b i))) := by rw [← map_sum,expand]
        _ = _ := rfl
    · rw [min_eq_right hdim]
      let b := finBasis k W
      let col (i : Fin (finrank k W)) : Dual k (Dual k V) :=
        F.comp (sr.flip (b i))
      let γ (i : Fin (finrank k W)) := (Module.evalEquiv k V).symm (col i)
      refine ⟨γ,b.coord,fun x => ?_⟩
      have expand : ∑ i, ((b.coord i).comp (res x)).smulRight (b i) = res x := by
        ext v
        simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,Module.Basis.coord_apply,b.sum_repr]
      calc
        ell x = F (res x) := factor x
        _ = ∑ i, F (((b.coord i).comp (res x)).smulRight (b i)) := by rw [← map_sum,expand]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          exact (Module.apply_evalEquiv_symm_apply k V ((b.coord i).comp (res x)) (col i)).symm
  · rintro ⟨γ,a,ha⟩ x hx
    rw [ha,hx]
    simp
end Grunwald
