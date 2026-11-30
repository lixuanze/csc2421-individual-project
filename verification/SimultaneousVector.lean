import Mathlib

/-!
# Geometric estimates for projected accounts

These lemmas verify the projection and mixture estimates used when the
auxiliary learner has Euclidean decisions.
-/

open Finset
open scoped RealInnerProductSpace

namespace MovementRegret.SimultaneousVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The drift of a mixture with fixed points and changing normalized weights. -/
theorem reweight_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (y : ι → E)
    (anchor : E) (hpq : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (hdiam : ∀ i ∈ s, ‖y i - anchor‖ ≤ 1) :
    ‖(∑ i ∈ s, q i • y i) - ∑ i ∈ s, p i • y i‖ ≤ ∑ i ∈ s, |q i - p i| := by
  have hzero : (∑ i ∈ s, (q i - p i)) = 0 := by
    rw [sum_sub_distrib, hpq, sub_self]
  have ha : (∑ i ∈ s, (q i - p i) • anchor) = 0 := by
    rw [← sum_smul, hzero, zero_smul]
  have heq : (∑ i ∈ s, q i • y i) - (∑ i ∈ s, p i • y i) =
      ∑ i ∈ s, (q i - p i) • (y i - anchor) := by
    simp only [smul_sub, sum_sub_distrib]
    rw [ha, sub_zero]
    simp only [sub_smul, sum_sub_distrib]
  rw [heq]
  apply (norm_sum_le s _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (hdiam i hi) (abs_nonneg (q i - p i))

/-- Moving base predictions with the normalized post-update weights costs at most
twice the old mixture's average step size times the gradient norm. -/
theorem base_drift_le {ι : Type*} (s : Finset ι) (p q η : ι → ℝ) (y y' : ι → E)
    {H : ℝ} (hH : 0 ≤ H) (hq : ∀ i ∈ s, 0 ≤ q i) (hη : ∀ i ∈ s, 0 ≤ η i)
    (hRatio : ∀ i ∈ s, q i ≤ 2 * p i)
    (hStep : ∀ i ∈ s, ‖y' i - y i‖ ≤ η i * H) :
    ‖(∑ i ∈ s, q i • y' i) - ∑ i ∈ s, q i • y i‖ ≤
      2 * H * ∑ i ∈ s, p i * η i := by
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  apply (norm_sum_le s _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq i hi)]
  calc
    _ ≤ q i * (η i * H) := mul_le_mul_of_nonneg_left (hStep i hi) (hq i hi)
    _ ≤ (2 * p i) * (η i * H) :=
      mul_le_mul_of_nonneg_right (hRatio i hi) (mul_nonneg (hη i hi) hH)
    _ = _ := by ring

omit [NormedSpace ℝ E] in
/-- Add the reweighting, projected-base, retirement, and birth costs. -/
theorem staged_movement_paid (x₀ x₁ x₂ x₃ x₄ : E) {μ slope step exit penalty δ : ℝ}
    (hμ : 0 ≤ μ) (hSlope : 0 ≤ slope) (hStep : 0 ≤ step) (hExit : 0 ≤ exit)
    (hPenalty : penalty = 64 * μ * (slope * step + exit))
    (hWeight : μ * ‖x₁ - x₀‖ ≤ 8 * μ * slope * step + 8 * (1/4096 : ℝ) * penalty)
    (hBase : μ * ‖x₂ - x₁‖ ≤ 2 * μ * slope * step)
    (hRetire : μ * ‖x₃ - x₂‖ ≤ 8 * μ * exit)
    (hBirth : μ * ‖x₄ - x₃‖ ≤ δ) :
    μ * ‖x₄ - x₀‖ ≤ penalty / 4 + δ := by
  have htriangle (a b c : E) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    calc
      ‖a-c‖ = ‖(a-b)+(b-c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hh : ‖x₄-x₀‖ ≤ ‖x₄-x₃‖ + ‖x₃-x₂‖ + ‖x₂-x₁‖ + ‖x₁-x₀‖ := by
    linarith only [htriangle x₄ x₃ x₀, htriangle x₃ x₂ x₀, htriangle x₂ x₁ x₀]
  have hm := mul_le_mul_of_nonneg_left hh hμ
  have hs := mul_nonneg (mul_nonneg hμ hSlope) hStep
  have he := mul_nonneg hμ hExit
  linarith only [hm, hWeight, hBase, hRetire, hBirth, hPenalty, hs, he]

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem projection_potential {X : Set F} (hc : Convex ℝ X) {p y u : F}
    (hy : y ∈ X) (hu : u ∈ X) (hmin : ‖p - y‖ = ⨅ w : X, ‖p - w‖) :
    ‖y - u‖ ^ 2 ≤ ‖p - u‖ ^ 2 := by
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin u hu
  have heq : p - u = (p-y) - (u-y) := by abel
  rw [heq, norm_sub_sq_real (p - y) (u - y), norm_sub_rev u y]
  nlinarith only [hi, sq_nonneg ‖p-y‖]

/-- A projected gradient step exists, costs at most its raw step, and
satisfies the one-step Euclidean regret inequality against every feasible point. -/
theorem projected_step {X : Set F} (hne : X.Nonempty) (hcomplete : IsComplete X)
    (hc : Convex ℝ X) {y g : F} (hy : y ∈ X) {η : ℝ} (hη : 0 < η) :
    ∃ y' ∈ X, ‖y' - y‖ ≤ η * ‖g‖ ∧
      ∀ u ∈ X, 2 * η * ⟪g, y - u⟫ ≤ ‖y - u‖^2 - ‖y' - u‖^2 + η^2 * ‖g‖^2 := by
  let p := y - η • g
  obtain ⟨y', hy', hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomplete hc p
  refine ⟨y', hy', ?_, ?_⟩
  · have hs := projection_potential hc hy' hy hp
    have peq : p - y = -(η • g) := by dsimp [p]; abel
    rw [peq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη.le (norm_nonneg _))).mp hs
  · intro u hu
    have hs := projection_potential hc hy' hu hp
    have peq : p - u = (y-u) - η • g := by dsimp [p]; abel
    rw [peq, norm_sub_sq_real (y - u) (η • g), real_inner_smul_right, real_inner_comm g (y-u),
      norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow] at hs
    linarith only [hs]

end Projection

end MovementRegret.SimultaneousVector
