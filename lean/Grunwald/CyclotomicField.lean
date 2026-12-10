/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Grunwald.Compositum
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
noncomputable section
namespace Grunwald
open IntermediateField

/-- Lemma 6.1 for the actual mod-p cyclotomic character. Choose a primitive
p-th root in the cyclotomic factor which does not lie in the ground field. -/
theorem cyclotomic_compositum_vanishing {F E W : Type} [Field F] [Field E] [Algebra F E]
    (K L : IntermediateField F E) [FiniteDimensional F K] [FiniteDimensional F L]
    [IsGalois F K] (M p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {M} F L]
    (disjoint : K ⊓ L = ⊥) (ζ : L) (hζ : IsPrimitiveRoot ζ p)
    (hbase : ζ ∉ Set.range (algebraMap F L))
    [AddCommGroup W] [Module (ZMod p) W] (ρ : Representation (ZMod p) Gal(K/F) W) :
    letI := IsCyclotomicExtension.isAbelianGalois {M} F L
    let A := Rep.of ((twistedDual ρ (hζ.autToPow F)).comp (restrictNormalHomSupProd K L))
    Subsingleton (groupCohomology.H1 A) ∧ Subsingleton (groupCohomology.H2 A) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {M} F L
  apply compositum_twisted_vanishing K L disjoint ρ
  intro h
  apply hbase
  apply (IsGalois.mem_range_algebraMap_iff_fixed ζ).mpr
  intro σ
  have hσ : hζ.autToPow F σ = 1 := DFunLike.congr_fun h σ
  simpa [hσ, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] using (hζ.autToPow_spec F σ).symm
end Grunwald
