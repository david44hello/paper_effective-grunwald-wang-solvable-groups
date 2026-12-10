/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace Grunwald
open Real

/-- Iteration of the constant-coefficient log-discriminant inequality in
Theorem 8.1. The hypotheses are needed only for the layers through s. -/
theorem layer_recurrence (d : ℕ → ℝ) (s : ℕ) {A B C : ℝ}
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hC : 2 * B / A ≤ C)
    (step : ∀ i < s, d (i + 1) ≤ A * d i + B) :
    d s ≤ A ^ s * (d 0 + C) := by
  have ha : 0 < A := by linarith
  have hc : 0 ≤ C := le_trans (by positivity) hC
  have hshift : B + C ≤ A * C := by
    have := (div_le_iff₀ ha).mp hC
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hc]
  have iter (i : ℕ) (hi : i ≤ s) : d i + C ≤ A ^ i * (d 0 + C) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        d (i+1) + C ≤ A * (d i + C) := by linarith [step i hi, hshift, mul_add A (d i) C]
        _ ≤ A * (A ^ i * (d 0 + C)) := by gcongr; exact ih (by omega)
        _ = A ^ (i+1) * (d 0 + C) := by ring
  linarith [iter s le_rfl]

/-- For s ≤ log₂ n the layer multiplier in (8.1) has a uniform explicit
quasi-polynomial bound. Here C₀ ≥ 1, as in the paper's choice of constant. -/
theorem quasipolynomial_multiplier {n C₀ : ℝ} (hn : 2 ≤ n) (hC : 1 ≤ C₀)
    (s : ℕ) (hs : (s : ℝ) ≤ log n / log 2) :
    (C₀ * n ^ 2 * log (n + 2)) ^ s ≤
      exp (((log C₀ / log 2 + 3) / log 2) * log (n + 2) ^ 2) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn0 : 0 < n := by linarith
  have hN : 0 < n + 2 := by linarith
  have hl : log 2 ≤ log (n+2) := log_le_log (by norm_num) (by linarith)
  have hlog : 0 < log (n+2) := lt_of_lt_of_le h2 hl
  have h0 : 0 < C₀ := by linarith
  have hnlog : log n ≤ log (n+2) := log_le_log hn0 (by linarith)
  have hcpos : 0 ≤ log C₀ / log 2 := div_nonneg (log_nonneg hC) h2.le
  have hc : log C₀ ≤ (log C₀ / log 2) * log (n+2) := by
    calc
      _ = (log C₀ / log 2) * log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hcpos
  have hm : log (C₀ * n ^ 2 * log (n+2)) ≤ (log C₀ / log 2 + 3) * log (n+2) := by
    rw [log_mul (by positivity) hlog.ne', log_mul h0.ne' (by positivity), log_pow]
    nlinarith [log_le_sub_one_of_pos hlog, hnlog, hc]
  have hs' := hs.trans (div_le_div_of_nonneg_right hnlog h2.le)
  rw [← exp_log (x := (C₀ * n ^ 2 * log (n+2)) ^ s) (by positivity), exp_le_exp, log_pow]
  calc
    _ ≤ (log (n+2) / log 2) * ((log C₀ / log 2 + 3) * log (n+2)) :=
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg s)).trans
        (mul_le_mul_of_nonneg_right hs' (by positivity))
    _ = _ := by ring
end Grunwald
