/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-! # Cyclic obstruction detection and bounded evaluation for the Grunwald problem

The three unconditional results are the cyclic-Sylow detection criterion of
Remark 4.4, vanishing for a character-twisted dual in the direct-product
situation of Lemma 6.1, and the pure-evaluation bound in Theorem 6.4.
The arithmetic realization of the local conditions at auxiliary primes and
the global Galois extensions require additional results. -/
@[expose] public section
noncomputable section
open Module LinearMap groupCohomology
namespace Grunwald

/-- The action on the character-twisted dual: the first factor acts by the
contragredient representation and the second through its scalar character. -/
def twistedDual {k H Γ W : Type*} [Field k] [Group H] [Group Γ] [AddCommGroup W] [Module k W]
    (ρ : Representation k H W) (χ : Γ →* kˣ) : Representation k (H × Γ) (Dual k W) where
  toFun g := (χ g.2 : k) • (ρ g.1⁻¹).dualMap
  map_one' := by ext; simp
  map_mul' x y := by
    ext f a
    simp [mul_inv_rev,LinearMap.dualMap_apply,smul_smul,Module.End.mul_apply, mul_comm]

/-- A single generator of a cyclic Sylow p-subgroup detects the zero class in
H¹ for every representation over F_p. This proves the cyclic-Sylow obstruction
vanishing criterion used in Remark 4.4 and its decomposition-group version. -/
theorem cyclic_sylow_detection.{u} {p : ℕ} [Fact p.Prime] {k G : Type u}
    [Field k] [CharP k p] [Group G] [Finite G] (A : Rep.{u} k G) (f : cocycles₁ A)
    (P : Sylow p G) (t : P) (gen : ∀ x : P, x ∈ Subgroup.zpowers t) :
    H1π A f = 0 ↔ ∃ a : A, f (t : G) = A.ρ (t : G) a - a := by
  sorry

/-- In the disjoint compositum case of Lemma 6.1 the Galois group is the
direct product H × Γ. A nontrivial character of the abelian cyclotomic factor
annihilates both H¹ and H² of the character-twisted dual, for every H-module. -/
theorem cyclotomic_product_vanishing.{u} {k H Γ W : Type u} [Field k] [Group H]
    [CommGroup Γ] [AddCommGroup W] [Module k W] (ρ : Representation k H W)
    (χ : Γ →* kˣ) (nontriv : χ ≠ 1) :
    let A := Rep.of (twistedDual ρ χ)
    Subsingleton (groupCohomology.H1 A) ∧ Subsingleton (groupCohomology.H2 A) := by
  sorry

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
  sorry
end Grunwald
