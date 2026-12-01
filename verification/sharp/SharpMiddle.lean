import SharpTargetRun
import SharpLearner

/-! # Combining all chronological copies of the projected-gradient master -/
namespace CSC2421.SharpTargetRun

open Finset SharpRouting
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This same real number is used for every Euclidean space and every horizon. -/
def middleConstant : ℝ := 672 * SharpBinRate.sum_class_scores_le.choose * Real.sqrt 2

/-- A uniform bound on the summed interior scores of the actual projected-gradient specialists. -/
theorem middle_bound : 0 < middleConstant ∧ ∀ (d : SharpLearner.Domain E)
    (T J a n : ℕ) (blocks : ℕ → Finset ℕ) (w : ℕ → ℕ) (h : ℕ → E) (u : E) (S : ℝ),
    let W := weight blocks w
    let H := adjacent W
    let F := (T:ℝ)^(1/5:ℝ)
    0 < T → a+n ≤ J → u ∈ d.X → W J = 0 → (∑ j ∈ range J, W j) ≤ T →
    (∀ j < J, 0 < W j) → (∀ j < J, ‖h j‖ ≤ H j) →
    (∀ j, ((blocks j).card:ℝ) ≤ 1 + Real.sqrt T/F + Real.sqrt ((W j:ℝ)/F)) →
    (∑ i ∈ range (n+1), ∑ t ∈ blocks (a+i), (w t:ℝ)^2) ≤ S →
    (∑ i ∈ range n, ⟪h (a+i), target (SharpLearner.prediction d) J T H h (a+i)-u⟫_ℝ) ≤
      middleConstant*F*Real.sqrt S := by
  let K := SharpBinRate.sum_class_scores_le.choose
  obtain ⟨hK,hKall⟩ := SharpBinRate.sum_class_scores_le.choose_spec
  change 0 < K at hK
  refine ⟨show 0 < 672*K*Real.sqrt 2 by positivity, ?_⟩
  intro d T J a n blocks w h u S W H F hT hend hu hlast htotal hpos hnorm hc hS
  let G := fun j ↦ ∑ t ∈ blocks j, (w t:ℝ)^2
  let bins := range (Nat.log 2 (2*T)+1)
  let f := fun j ↦ ⟪h j, target (SharpLearner.prediction d) J T H h j-u⟫_ℝ
  have hl : Learns (SharpLearner.prediction d) u :=
    fun v _ _ _ hr he hv ↦ SharpLearner.stream_interval d v hr he hv hu
  have pos (j : ℕ) : 0 ≤ G j := sum_nonneg fun i _ ↦ sq_nonneg _
  have bound (e : Bool) : (∑ k ∈ bins, scores J T H a n f e k) ≤
      336*K*F*Real.sqrt 2*Real.sqrt S := by
    let energy := SharpAssembly.classEnergy G (fun j ↦ decide (j%2=1)) (fun j ↦ bin T (H j)) a n e
    have henergy : ∑ k ∈ bins, energy k ≤ 2*S :=
      (SharpAssembly.class_energy_le G pos _ _ _ _ _ bins).trans
        (mul_le_mul_of_nonneg_left hS (by norm_num))
    have he0 (k : ℕ) : 0 ≤ energy k := sum_nonneg fun i _ ↦ add_nonneg (pos _) (pos _)
    have hbins := hKall T hT energy (2*S) he0 henergy
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hbins
    calc
      _ ≤ ∑ k ∈ bins, 336*(Real.sqrt (SharpBinRate.binCoefficient T k)*Real.sqrt (energy k)) := by
        apply sum_le_sum
        intro k _
        simpa only [mul_assoc] using
          score_bound hT hend blocks w (SharpLearner.prediction d) h u hl hlast htotal hpos hnorm hc e k
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hbins (by norm_num : 0 ≤ (336:ℝ))).trans_eq (by dsimp [F]; ring)
  have hh : ∀ j < J, 0 < H j ∧ H j ≤ 2*T := by
    intro j hj
    exact ⟨lt_of_lt_of_le (hpos j hj) (Nat.le_add_right ..),
      (single_le_sum (f := H) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj)).trans
        (adjacent_total W J T hlast htotal)⟩
  change (∑ i ∈ range n, f (a+i)) ≤ _
  rw [← scores_sum J T H a n f hend hh]
  change _ ≤ (672*K*Real.sqrt 2)*F*Real.sqrt S
  linarith only [bound false, bound true]

end
end CSC2421.SharpTargetRun
