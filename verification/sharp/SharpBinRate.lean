import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Dyadic classes in the sharp fifth-root bound

The coefficient sum uses all classes up to the integer base-two logarithm of twice the horizon.
We dominate it by a single summable geometric moment, uniformly in the horizon.
-/

namespace CSC2421.SharpBinRate

open Finset

private noncomputable def moment (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 * (99 / 100 : ℝ) ^ k

private theorem moment_summable : Summable moment := by
  let r : ℝ := 99 / 100
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  refine (h2.add ((h1.mul_left 2).add h0)).congr fun k ↦ ?_
  simp only [moment, Pi.add_apply, pow_one, pow_zero, one_mul, r]
  ring

private theorem scale_term {t : ℝ} (ht : 1 ≤ t) (k : ℕ) (hk : (2 : ℝ) ^ k ≤ 2 * t ^ 10) :
    1 + t ^ 3 + Real.sqrt (2 * t ^ 8 / (2 : ℝ) ^ k)
      ≤ (6 * t ^ 4) * (99 / 100 : ℝ) ^ k := by
  let u := (100 / 99 : ℝ) ^ k
  have ht0 : 0 ≤ t := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have h2 : 0 < (2 : ℝ) ^ k := by positivity
  have h10 : u ^ 10 ≤ (2 : ℝ) ^ k := by
    calc
      u ^ 10 = ((100 / 99 : ℝ) ^ 10) ^ k := by
        simp only [u, ← pow_mul, Nat.mul_comm k 10]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hu2 : u ^ 2 ≤ (2 : ℝ) ^ k := by
    calc
      u ^ 2 = ((100 / 99 : ℝ) ^ 2) ^ k := by
        simp only [u, ← pow_mul, Nat.mul_comm k 2]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hub : u ≤ 2*t := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
    calc
      u ^ 10 ≤ 2 * t ^ 10 := h10.trans hk
      _ ≤ (2*t)^10 := by rw [mul_pow]; gcongr; norm_num
  have hcube : 1 + t ^ 3 ≤ 2 * t ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht 3
    norm_num at h
    linarith
  have hsmall : (1 + t ^ 3) * u ≤ 4 * t ^ 4 := calc
    _ ≤ (2 * t ^ 3) * (2 * t) := mul_le_mul hcube hub hu.le (by positivity)
    _ = _ := by ring
  have hsqrt : Real.sqrt (2 * t ^ 8 / (2 : ℝ)^k) * u ≤ 2 * t ^ 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      2 * t ^ 8 / (2 : ℝ) ^ k * u ^ 2 ≤ 2 * t ^ 8 / (2 : ℝ) ^ k * 2 ^ k :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = 2 * t ^ 8 := div_mul_cancel₀ _ h2.ne'
      _ ≤ (2 * t ^ 4) ^ 2 := by nlinarith [sq_nonneg (t^4)]
  have h_inv : (99 / 100 : ℝ)^k * u = 1 := by
    dsimp [u]
    rw [← mul_pow]
    norm_num
  apply (mul_le_mul_iff_of_pos_right hu).mp
  rw [mul_assoc (6*t^4), h_inv, mul_one, add_mul]
  linarith

/-- The squared multiplier coefficient from the manuscript's dyadic estimate. -/
noncomputable def binCoefficient (T k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 2 *
    (1 + Real.sqrt T / (T : ℝ) ^ (1/5 : ℝ) +
      Real.sqrt ((2 * (T : ℝ) / (2 : ℝ) ^ k) / (T : ℝ) ^ (1/5 : ℝ)))

/-- All dyadic classes together have squared coefficient at most a universal constant
times the horizon to the power two fifths. -/
theorem bin_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
      ∑ k ∈ range (Nat.log 2 (2*T) + 1), binCoefficient T k ≤ C * (T : ℝ) ^ (2/5 : ℝ) := by
  let B : ℝ := ∑' k, moment k
  have hn : 0 ≤ B := tsum_nonneg (fun k ↦ by dsimp [moment]; positivity)
  refine ⟨6*(B+1), by positivity, ?_⟩
  intro T hT
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hT0 : 0 ≤ (T:ℝ) := by positivity
  let t : ℝ := (T : ℝ) ^ (1/10 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hT' (by norm_num)
  have htpos : 0 < t := by linarith
  have tp (n : ℕ) : t ^ n = (T : ℝ) ^ ((1/10 : ℝ) * n) := by
    rw [Real.rpow_mul hT0, Real.rpow_natCast]
  have t10 : t^10 = (T:ℝ) := by rw [tp]; norm_num
  have t2 : t^2 = (T:ℝ) ^ (1/5:ℝ) := by rw [tp]; norm_num
  have t4 : t^4 = (T:ℝ) ^ (2/5:ℝ) := by rw [tp]; norm_num
  have t5 : t^5 = Real.sqrt (T:ℝ) := by rw [tp, Real.sqrt_eq_rpow]; norm_num
  let I := range (Nat.log 2 (2*T)+1)
  have pointwise (k : ℕ) (h : k ∈ I) : binCoefficient T k ≤ (6*t^4) * moment k := by
    have hk : k ≤ Nat.log 2 (2*T) := Nat.le_of_lt_succ (mem_range.mp h)
    have hlog := Nat.pow_log_le_self 2 (x := 2*T) (by omega)
    have hbound : (2 : ℕ)^k ≤ 2*T := (Nat.pow_le_pow_right (by decide) hk).trans hlog
    have hbound' : (2 : ℝ)^k ≤ 2*t^10 := by rw [t10]; exact_mod_cast hbound
    have ha : t^5/t^2 = t^3 := by field_simp; ring
    have hb : 2*t^10/(2:ℝ)^k/t^2 = 2*t^8/(2:ℝ)^k := by field_simp; ring
    rw [binCoefficient, ← t5, ← t2, ← t10, ha, hb, moment]
    calc
      _ ≤ ((k : ℝ)+1)^2 * ((6*t^4)*(99/100:ℝ)^k) :=
        mul_le_mul_of_nonneg_left (scale_term ht k hbound') (by positivity)
      _ = _ := by ring
  calc
    ∑ k ∈ I, binCoefficient T k ≤ ∑ k ∈ I, (6*t^4)*moment k :=
      sum_le_sum pointwise
    _ = (6*t^4) * ∑ k ∈ I, moment k := (mul_sum ..).symm
    _ ≤ (6*t^4)*B := mul_le_mul_of_nonneg_left
      (moment_summable.sum_le_tsum I (fun k _ ↦ by dsimp [moment]; positivity)) (by positivity)
    _ ≤ 6*(B+1)*(T:ℝ)^(2/5:ℝ) := by rw [← t4]; nlinarith [sq_nonneg (t^2)]

/-- Cauchy--Schwarz gives the fifth-root bound for arbitrary nonnegative class energies.
The hypothesis on total energy is what the physical overlap count supplies. -/
theorem sum_class_scores_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 1 ≤ T → ∀ (E : ℕ → ℝ) (S : ℝ),
      (∀ k, 0 ≤ E k) → (∑ k ∈ range (Nat.log 2 (2*T)+1), E k) ≤ S →
      (∑ k ∈ range (Nat.log 2 (2*T)+1), Real.sqrt (binCoefficient T k) * Real.sqrt (E k))
        ≤ C * (T : ℝ) ^ (1/5 : ℝ) * Real.sqrt S := by
  obtain ⟨C, hC, hsum⟩ := bin_sum_le
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro T hT E S hE hS
  let I := range (Nat.log 2 (2*T)+1)
  have bn (k : ℕ) : 0 ≤ binCoefficient T k := by dsimp [binCoefficient]; positivity
  have hc := Real.sqrt_le_sqrt (hsum T hT)
  rw [Real.sqrt_mul hC.le] at hc
  have hr : Real.sqrt ((T : ℝ) ^ (2/5:ℝ)) = (T : ℝ) ^ (1/5:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg T)]
    norm_num
  rw [hr] at hc
  exact (Real.sum_sqrt_mul_sqrt_le I bn hE).trans
    (mul_le_mul hc (Real.sqrt_le_sqrt hS) (by positivity) (by positivity))

end CSC2421.SharpBinRate
