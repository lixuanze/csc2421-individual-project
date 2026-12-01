import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Interval specialist accounting for the sharp fifth-root learner

The weight step uses scalar linear losses of active experts. The final regret bound takes the
chosen expert's projected-gradient guarantee on its active interval as a separate input.
-/

namespace CSC2421.SharpSpecialist

open scoped BigOperators InnerProductSpace

/-- The rate-weighted prediction keeps the total weight of the active specialists constant.
Inactive specialists keep their old weights. -/
theorem active_mass {ι : Type*} (S : Finset ι) (q η loss : ι → ℝ)
    (hd : (∑ i ∈ S, q i * η i) ≠ 0) :
    let z := (∑ i ∈ S, q i * η i * loss i) / (∑ i ∈ S, q i * η i)
    (∑ i ∈ S, q i * (1 + η i * (z - loss i))) = ∑ i ∈ S, q i := by
  dsimp only
  let z := (∑ i ∈ S, q i * η i * loss i) / (∑ i ∈ S, q i * η i)
  change (∑ i ∈ S, q i * (1 + η i * (z - loss i))) = _
  have hstep (i : ι) : q i * (1 + η i * (z - loss i)) =
      q i + ((q i * η i) * z - q i * η i * loss i) := by ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  dsimp [z]
  field_simp

/-- Linear loss at the rate-weighted mean is the scalar mean in `active_mass`. -/
theorem mixture_score {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (q η : ι → ℝ) (y : ι → E) (g : E) :
    ⟪g, (∑ i ∈ S, q i * η i)⁻¹ • (∑ i ∈ S, (q i * η i) • y i)⟫_ℝ =
      (∑ i ∈ S, q i * η i * ⟪g, y i⟫_ℝ) / (∑ i ∈ S, q i * η i) := by
  simp only [real_inner_smul_right, inner_sum, div_eq_inv_mul]

/-- Every positive-mass specialist is bounded above by the total normalized weight. -/
theorem individual_weight_le_one {ι : Type*} (S : Finset ι) {j : ι} (hj : j ∈ S)
    (q : ι → ℝ) (hq : ∀ i ∈ S, 0 ≤ q i) (hs : ∑ i ∈ S, q i = 1) : q j ≤ 1 :=
  (Finset.single_le_sum hq hj).trans_eq hs

private theorem log_quadratic {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have ht := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 4
  have hsum : (∑ i ∈ Finset.range 4, (-x) ^ (i + 1) / ((i : ℝ) + 1)) =
      -x + x^2 / 2 - x^3 / 3 + x^4 / 4 := by norm_num [Finset.sum_range_succ]; ring
  rw [hsum, abs_neg, sub_neg_eq_add] at ht
  have h3 : |x|^3 ≤ x^2 / 2 := by
    have hp := mul_le_mul_of_nonneg_left hx (sq_nonneg |x|)
    rw [← sq_abs x]
    nlinarith only [hp]
  have h4 : |x|^4 ≤ x^2 / 4 := by
    have hp := mul_le_mul h3 hx (abs_nonneg x) (by positivity)
    nlinarith only [hp]
  have h5 : |x|^5 ≤ x^2 / 8 := by
    have hp := mul_le_mul h4 hx (abs_nonneg x) (by positivity)
    nlinarith only [hp]
  have herr : |x|^5 / (1 - |x|) ≤ x^2 / 4 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - |x|)).2
    have hp := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
    nlinarith only [h5, hp]
  have h3' : -(x^2 / 2) ≤ x^3 := by
    rw [← abs_pow] at h3
    exact (abs_le.mp h3).1
  have h4' : x^4 ≤ x^2 / 4 := by
    rw [← abs_pow] at h4
    exact (abs_le.mp h4).2
  linarith [(abs_le.mp (ht.trans herr)).1, sq_nonneg x]

/-- The product-based update over an active window bounds the master's excess over the chosen
expert. The weight before the window is the reciprocal of the total number of experts. -/
theorem specialist_gain (r : ℕ) (M η : ℝ) (q e : ℕ → ℝ) (hM : 0 < M) (hη : 0 < η)
    (hηsmall : η ≤ 1/2) (hstart : q 0 = M⁻¹) (hend : q r ≤ 1)
    (he : ∀ t < r, |e t| ≤ 1)
    (hstep : ∀ t < r, q (t+1) = q t * (1 + η * e t)) :
    (∑ t ∈ Finset.range r, e t) ≤ Real.log M / η + η * r := by
  have hb (t : ℕ) (ht : t < r) : |η * e t| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hη]
    exact (mul_le_of_le_one_right hη.le (he t ht)).trans hηsmall
  have hfac (t : ℕ) (ht : t < r) : 0 < 1 + η * e t := by
    linarith [(abs_le.mp (hb t ht)).1]
  have hpos (k : ℕ) (hk : k ≤ r) : 0 < q k := by
    induction k with
    | zero => rw [hstart]; positivity
    | succ k ih => rw [hstep k (by omega)]; exact mul_pos (ih (by omega)) (hfac k (by omega))
  have hlog (k : ℕ) (hk : k ≤ r) :
      η * (∑ t ∈ Finset.range k, e t) - k * η^2 ≤ Real.log (q k) - Real.log (q 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < r := by omega
      have hprev := ih (by omega)
      have hone := log_quadratic (hb k hk')
      have hsq : (e k)^2 ≤ 1 := by
        rw [← sq_abs (e k)]
        exact (sq_le_one_iff₀ (abs_nonneg _)).2 (he k hk')
      have hv := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
      rw [hstep k hk', Real.log_mul (hpos k (by omega)).ne' (hfac k hk').ne',
        Finset.sum_range_succ, Nat.cast_succ]
      nlinarith
  have hl := hlog r le_rfl
  rw [hstart, Real.log_inv] at hl
  have he' : Real.log (q r) ≤ 0 := Real.log_nonpos (hpos r le_rfl).le hend
  have ht : η * (∑ t ∈ Finset.range r, e t) ≤ Real.log M + η ^ 2 * r := by nlinarith
  calc
    (∑ t ∈ Finset.range r, e t) ≤ (Real.log M + η^2 * r) / η := by
      rw [le_div_iff₀ hη]
      simpa [mul_comm] using ht
    _ = _ := by field_simp; ring

/-- Adding the projected-gradient expert's regret gives an explicit all-interval rate.
Here `r` is the selected specialist's active length, and `M ≤ N²` bounds the pool size. -/
theorem interval_regret {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (M : ℝ) (hM : 0 < M) (hcount : M ≤ (N : ℝ)^2)
    (q e expert : ℕ → ℝ) (hstart : q 0 = M⁻¹) (hend : q r ≤ 1)
    (he : ∀ t < r, |e t| ≤ 1)
    (hstep : ∀ t < r, q (t+1) = q t * (1 + 1 / (2 * Real.sqrt r) * e t))
    (hexpert : (∑ t ∈ Finset.range r, expert t) ≤ Real.sqrt r) :
    (∑ t ∈ Finset.range r, (e t + expert t)) ≤
      7 * Real.log (2 * N) * Real.sqrt r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hroot : 1 ≤ Real.sqrt (r : ℝ) := by
    have h := Real.sqrt_le_sqrt hr'
    simpa using h
  have hrootpos : 0 < Real.sqrt (r : ℝ) := by linarith
  have hrate : 1 / (2 * Real.sqrt (r : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hgain := specialist_gain r M (1 / (2 * Real.sqrt r)) q e hM (by positivity)
    hrate hstart hend he hstep
  have htol : 1 / (2 * Real.sqrt (r : ℝ)) * r = Real.sqrt r / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (r : ℝ) by positivity)]
  rw [htol, div_div_eq_mul_div, div_one] at hgain
  have hlogM : Real.log M ≤ 2 * Real.log (2 * N) := by
    calc
      Real.log M ≤ Real.log ((N : ℝ)^2) := Real.log_le_log hM hcount
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by gcongr; linarith
  have hlog2 : (1/2 : ℝ) ≤ Real.log (2 * N) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) (by linarith))
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ Real.log M * (2 * Real.sqrt r) + Real.sqrt r / 2 + Real.sqrt r :=
      add_le_add hgain hexpert
    _ ≤ 7 * Real.log (2 * N) * Real.sqrt r := by
      have h1 := mul_le_mul_of_nonneg_right hlogM hrootpos.le
      have h2 := mul_le_mul_of_nonneg_right hlog2 hrootpos.le
      linarith

end CSC2421.SharpSpecialist
