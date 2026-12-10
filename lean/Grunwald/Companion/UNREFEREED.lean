/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-! UNREFEREED inputs from Theorem 2.1. Each use takes its input as a parameter. -/
@[expose] public section
noncomputable section
namespace Grunwald.Companion
open NumberField Module
open scoped Topology

/-- Values of the pole-removed zeta function in its open half-plane of convergence. -/
def regularizedSeries (F : Type) [Field F] [NumberField F] (s : ℂ) : ℂ :=
  (s - 1) * dedekindZeta F s

/-- The entire continuation and the location of all its positive-real-part zeros. -/
def ExtendedRH : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = regularizedSeries F s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

/-- Number of binary exponentiations applied to the seed in Theorem 2.1. -/
def expTower (height seed : ℕ) : ℕ := (fun t : ℕ => 2 ^ t)^[height] seed

def torsionConstant (a g : ℕ) : ℕ :=
  expTower 5 (2 ^ (7 * (a + 4) ^ 4) * (g + 1) ^ 6)

/-- Elements of the ideal class group killed by ell. -/
abbrev ClassTorsion (F : Type) [Field F] [NumberField F] (ell : ℕ) :=
  {x : ClassGroup (𝓞 F) // x ^ ell = 1}

/-- Five-exponential class-group estimate, written with the degree of F itself. -/
def ClassTorsionEstimate : Prop := ∀ (F : Type) [Field F] [NumberField F] (ell g : ℕ),
  0 < ell → (Nat.card (ClassTorsion F ell) : ℝ) ≤
    torsionConstant ((finrank ℚ F + 1) * ell) g *
      |(discr F : ℝ)| ^ (1 / (g + 1 : ℝ))

/-- The analytic implication of Proposition 2.2. An entire factor of the
pole-removed zeta function inherits the zero bound from ERH. The arithmetic
factorization is supplied on the region of convergence only. -/
theorem zeros_of_entire_factor (herh : ExtendedRH) (F : Type) [Field F] [NumberField F]
    (L R : ℂ → ℂ) (hL : Differentiable ℂ L) (hR : Differentiable ℂ R)
    (factor : ∀ s : ℂ, 1 < s.re → regularizedSeries F s = L s * R s)
    {s : ℂ} (hs : 0 < s.re) (hzero : L s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, hZ, hseries, hline⟩ := herh F
  have eqn : Z = fun z => L z * R z := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ))
      (fun z _ => hZ.analyticAt z) (fun z _ => (hL.mul hR).analyticAt z)
    have half : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change (1 : ℝ) < (2 : ℂ).re; norm_num)
    filter_upwards [half] with z hz using (hseries z hz).trans (factor z hz)
  apply hline s hs
  simp [eqn, hzero]

/-- The class-group input bounds every quotient of its torsion, uniformly for
fields of a fixed degree, with any positive discriminant exponent. -/
theorem torsion_quotient_epsilon (htor : ClassTorsionEstimate) (d ell : ℕ) (hell : 0 < ell)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (Q : Type) (f : ClassTorsion F ell → Q), Function.Surjective f →
        (Nat.card Q : ℝ) ≤ C * |(discr F : ℝ)| ^ ε := by
  obtain ⟨g, hg⟩ := exists_nat_gt (1 / ε)
  refine ⟨torsionConstant ((d+1)*ell) g, ?_⟩
  intro F _ _ hd Q f hf
  have hexp : 1 / (g + 1 : ℝ) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (g : ℝ) + 1)).mpr
    nlinarith [(div_lt_iff₀ hε).mp hg]
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  calc
    (Nat.card Q : ℝ) ≤ Nat.card (ClassTorsion F ell) := by
      exact_mod_cast Nat.card_le_card_of_surjective f hf
    _ ≤ _ := htor F ell g hell
    _ ≤ _ := by
      rw [hd]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdisc hexp) (by positivity)
end Grunwald.Companion
