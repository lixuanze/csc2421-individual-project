import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! From the size and regret of a parity/bin subsequence to the energies of its physical blocks. -/

namespace CSC2421.SharpClassScores

open Finset
noncomputable section

/-- A class of targets of weight > τ/2 can occur only so often in total mass 2T. -/
theorem dyadic_card {ι : Type*} (all cls : Finset ι) (H : ι → ℝ) {T τ : ℝ} (k : ℕ)
    (hT : 0 < T) (hτ : τ = 2 * T / 2^k) (hsub : cls ⊆ all) (hpos : ∀ i ∈ all, 0 ≤ H i)
    (hbin : ∀ i ∈ cls, τ/2 < H i) (hmass : ∑ i ∈ all, H i ≤ 2*T) :
    (cls.card : ℝ) ≤ 2^(k+1) := by
  have hc : (cls.card : ℝ) * (τ/2) ≤ ∑ i ∈ cls, H i := by
    calc
      _ = ∑ _i ∈ cls, τ/2 := by simp
      _ ≤ _ := sum_le_sum fun i hi ↦ (hbin i hi).le
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ ↦ hpos j hj)
  have hbound := hc.trans (hsum.trans hmass)
  subst τ
  have hpos2 : 0 < (2:ℝ)^k := by positivity
  rw [show 2*T/2^k/2 = T/2^k by ring, ← mul_div_assoc, div_le_iff₀ hpos2] at hbound
  rw [pow_succ]
  exact (le_of_mul_le_mul_right (by nlinarith only [hbound]) hT)

/-- The log of the size of a nonempty stream is controlled by its bin index. -/
theorem log_count {N k : ℕ} (hN : 0 < N) (hc : (N:ℝ) ≤ 2^(k+1)) :
    Real.log (2*N) ≤ 2*(k+1:ℝ) := by
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)*N)
    (mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (2:ℝ)))
  rw [← pow_succ', Real.log_pow] at h
  have hal : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  push_cast at h
  have hpos : 0 ≤ (k:ℝ) + 1 + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hal hpos]

/-- Scaling by a bin's upper edge makes each feedback vector a legal stream input. -/
theorem unit_feedback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E)
    {H τ : ℝ} (hτ : 0 < τ) (hn : ‖h‖ ≤ H) (hbin : H ≤ τ) : ‖τ⁻¹ • h‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
  calc
    _ ≤ τ⁻¹ * τ := mul_le_mul_of_nonneg_left (hn.trans hbin) (inv_nonneg.mpr hτ.le)
    _ = 1 := inv_mul_cancel₀ hτ.ne'

/-- Multiplying the normalized linear scores by τ recovers the physical target scores. -/
theorem rescale_scores {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (h gap : ι → E) {τ : ℝ} (hτ : 0 < τ) :
    ∑ i ∈ s, inner (𝕜 := ℝ) (h i) (gap i) =
      τ * ∑ i ∈ s, inner (𝕜 := ℝ) (τ⁻¹ • h i) (gap i) := by
  simp_rw [real_inner_smul_left, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]

/-- Squared length of two adjacent groups, bounded directly from their lists of block lengths. -/
theorem adjacent_mass_sq {ι : Type*} (A B : Finset ι) (w : ι → ℝ) {d F τ : ℝ}
    (hF : 0 < F) (hw : ∀ i, 0 ≤ w i)
    (hbin : (∑ i ∈ A, w i) + ∑ i ∈ B, w i ≤ τ)
    (hnA : (A.card:ℝ) ≤ d + Real.sqrt ((∑ i ∈ A, w i)/F))
    (hnB : (B.card:ℝ) ≤ d + Real.sqrt ((∑ i ∈ B, w i)/F)) :
    ((∑ i ∈ A, w i) + ∑ i ∈ B, w i)^2 ≤
      2*(d+Real.sqrt (τ/F))*((∑ i ∈ A, w i^2) + ∑ i ∈ B, w i^2) := by
  have mass (s : Finset ι) : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i _ ↦ hw i
  have energy (s : Finset ι) : 0 ≤ ∑ i ∈ s, w i^2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have cs (s : Finset ι) : (∑ i ∈ s, w i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, w i^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1:ℝ)) w
  have count {s : Finset ι} (hm : ∑ i ∈ s, w i ≤ τ)
      (hn : (s.card:ℝ) ≤ d + Real.sqrt ((∑ i ∈ s, w i)/F)) :
      (∑ i ∈ s, w i)^2 ≤ (d+Real.sqrt (τ/F)) * ∑ i ∈ s, w i^2 := by
    apply (cs s).trans
    apply mul_le_mul_of_nonneg_right _ (energy s)
    exact hn.trans (add_le_add_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm hF.le)) d)
  have h₁ := count (show ∑ i ∈ A, w i ≤ τ by linarith [mass B]) hnA
  have h₂ := count (show ∑ i ∈ B, w i ≤ τ by linarith [mass A]) hnB
  nlinarith [sq_nonneg ((∑ i ∈ A, w i) - ∑ i ∈ B, w i)]

/-- The lower edge of a weight bin permits the unit-vector stream to be rescaled
using its members' squared weights rather than their count. -/
theorem scaled_count {ι : Type*} (u : Finset ι) (H : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hbin : ∀ j ∈ u, τ/2 < H j) :
    τ * Real.sqrt u.card ≤ 2 * Real.sqrt (∑ j ∈ u, H j^2) := by
  have hs : (u.card:ℝ) * (τ/2)^2 ≤ ∑ j ∈ u, H j^2 := by
    calc
      _ = ∑ _j ∈ u, (τ/2)^2 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (by positivity) (hbin j hj).le 2
  have hc : 0 ≤ (u.card:ℝ) := by positivity
  have he : 0 ≤ ∑ j ∈ u, H j^2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hc, Real.sqrt_sq (by positivity : 0 ≤ τ/2)] at h
  nlinarith

/-- Supply the normalized stream's interval-regret inequality, cardinality and membership
of the selected class, and each group's actual block weights and count bound. -/
theorem class_score {ι : Type*} (u : Finset ℕ) (blocks : ℕ → Finset ι) (w : ι → ℝ)
    (H : ℕ → ℝ) {N k : ℕ} {F d τ C score : ℝ} (hN : 0 < N)
    (hc : (N:ℝ) ≤ 2^(k+1)) (hF : 0 < F) (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i)
    (hH : ∀ j ∈ u, H j = (∑ i ∈ blocks j, w i) + ∑ i ∈ blocks (j+1), w i)
    (hbin : ∀ j ∈ u, τ/2 < H j ∧ H j ≤ τ)
    (hcount : ∀ j, ((blocks j).card:ℝ) ≤ d + Real.sqrt ((∑ i ∈ blocks j, w i)/F))
    (hstream : score ≤ C * Real.log (2*N) * (τ * Real.sqrt u.card)) :
    score ≤ 6*C*(k+1:ℝ) * Real.sqrt ((d + Real.sqrt (τ/F)) *
      ∑ j ∈ u, ((∑ i ∈ blocks j, w i^2) + ∑ i ∈ blocks (j+1), w i^2)) := by
  let E := ∑ j ∈ u, ((∑ i ∈ blocks j, w i^2) + ∑ i ∈ blocks (j+1), w i^2)
  let K := d + Real.sqrt (τ/F)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hvar : ∑ j ∈ u, H j^2 ≤ 2 * K * E := by
    dsimp [E]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [hH j hj]
    exact adjacent_mass_sq _ _ w hF hw ((hH j hj).symm.trans_le (hbin j hj).2)
      (hcount j) (hcount (j+1))
  have hmag := scaled_count u H hτ (fun j hj ↦ (hbin j hj).1)
  have hroot : Real.sqrt (∑ j ∈ u, H j^2) ≤ (3/2 : ℝ) * Real.sqrt (K*E) := by
    apply (Real.sqrt_le_sqrt hvar).trans
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hmag' : τ * Real.sqrt u.card ≤ 3 * Real.sqrt (K*E) := by linarith
  change score ≤ 6*C*(k+1:ℝ)*Real.sqrt (K*E)
  calc
    score ≤ C * Real.log (2*N) * (τ * Real.sqrt u.card) := hstream
    _ ≤ (C * (2*(k+1:ℝ))) * (3 * Real.sqrt (K*E)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (log_count hN hc) hC) hmag' (by positivity)
      positivity
    _ = _ := by ring

end
end CSC2421.SharpClassScores
