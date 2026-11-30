import Mathlib

/-!
# Projected subgradient descent on an announced interval

The announced interval is reindexed by `Finset.range n`. The diagonal supporting slope
controls each loss difference. The proofs include the exact projection, the potential telescope,
the optimizing step size, and both finite history charges. The final theorem takes the
coordinate-wise regret decomposition as a premise.
-/

open Finset

namespace MovementRegret.AnnouncedInterval

/-- Euclidean projection onto the scalar feasible interval. -/
def project (y : ℝ) : ℝ :=
  max (-1) (min 1 y)

theorem project_mem (y : ℝ) : -1 ≤ project y ∧ project y ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem project_eq_self {y : ℝ} (hy : -1 ≤ y ∧ y ≤ 1) : project y = y := by
  simp [project, min_eq_right hy.2, max_eq_right hy.1]

theorem project_nearest (y : ℝ) {u : ℝ} (hu : -1 ≤ u ∧ u ≤ 1) :
    |y - project y| ≤ |y - u| := by
  by_cases hy : y < -1
  · have hy1 : y ≤ 1 := by linarith
    rw [project, min_eq_right hy1, max_eq_left hy.le,
      abs_of_nonpos (by linarith : y - (-1) ≤ 0),
      abs_of_nonpos (by linarith [hu.1] : y - u ≤ 0)]
    linarith [hu.1]
  · by_cases hy1 : y ≤ 1
    · rw [project_eq_self ⟨le_of_not_gt hy, hy1⟩, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [project, min_eq_left (le_of_not_ge hy1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        abs_of_nonneg (by linarith : 0 ≤ y - 1),
        abs_of_nonneg (by linarith [hu.2] : 0 ≤ y - u)]
      linarith [hu.2]

theorem project_nonexpansive (x y : ℝ) : |project x - project y| ≤ |x - y| := by
  calc
    _ ≤ max |(-1 : ℝ) - (-1)| |min 1 x - min 1 y| :=
      abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 x - min 1 y| := by simp
    _ ≤ max |(1 : ℝ) - 1| |x - y| := abs_min_sub_min_le_max _ _ _ _
    _ = _ := by simp

/-- The bounded projected step can move by at most its step size. -/
theorem step_movement_le {x v η : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (hv : |v| ≤ 1)
    (hη : 0 ≤ η) :
    |project (x - η * v) - x| ≤ η := by
  calc
    _ ≤ |x - η * v - x| := by
      simpa only [project_eq_self hx] using project_nonexpansive (x - η * v) x
    _ = η * |v| := by
      rw [show x - η * v - x = -(η * v) by ring, abs_neg, abs_mul, abs_of_nonneg hη]
    _ ≤ η := by simpa using mul_le_mul_of_nonneg_left hv hη

/-- The potential inequality for one diagonal supporting slope and one projected update. -/
theorem scaled_step_regret_le {x u v δ η : ℝ} (hu : -1 ≤ u ∧ u ≤ 1) (hη : 0 ≤ η)
    (hsupport : δ ≤ v * (x - u)) :
    2 * η * δ ≤ (x - u)^2 - (project (x - η * v) - u)^2 + η^2 * v^2 := by
  have hdist : |project (x - η * v) - u| ≤ |x - η * v - u| := by
    simpa only [project_eq_self hu] using project_nonexpansive (x - η * v) u
  have hsquare := sq_le_sq.mpr hdist
  have hs := mul_le_mul_of_nonneg_left hsupport (show 0 ≤ 2 * η by positivity)
  nlinarith only [hsquare, hs]

/-- The exact telescope retains both endpoint potentials and the sum of squared slopes. -/
theorem diagonal_regret_telescope (x v δ : ℕ → ℝ) (u η : ℝ) (n : ℕ)
    (hu : -1 ≤ u ∧ u ≤ 1) (hη : 0 < η)
    (hstep : ∀ t < n, x (t + 1) = project (x t - η * v t))
    (hsupport : ∀ t < n, δ t ≤ v t * (x t - u)) :
    (∑ t ∈ range n, δ t) ≤
      ((x 0 - u)^2 - (x n - u)^2) / (2 * η) +
        (η / 2) * ∑ t ∈ range n, (v t)^2 := by
  have hsum :
      (∑ t ∈ range n, 2 * η * δ t) ≤
        ∑ t ∈ range n, ((x t - u)^2 - (x (t + 1) - u)^2 + η^2 * (v t)^2) := by
    apply Finset.sum_le_sum
    intro t ht
    have htn := Finset.mem_range.mp ht
    rw [hstep t htn]
    exact scaled_step_regret_le hu hη.le (hsupport t htn)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub', ← Finset.mul_sum] at hsum
  have hcancel :
      (((x 0 - u)^2 - (x n - u)^2) / (2 * η) + (η / 2) *
        (∑ t ∈ range n, (v t)^2)) * (2 * η) =
      (x 0 - u)^2 - (x n - u)^2 + η^2 * (∑ t ∈ range n, (v t)^2) := by
    field_simp [ne_of_gt hη]
    ring
  apply le_of_mul_le_mul_right _ (show 0 < 2 * η by positivity)
  rw [hcancel]
  convert hsum using 1
  ring

/-- The announced-interval bound uses the diameter and the bound on each supporting slope. -/
theorem diagonal_regret_le (x v δ : ℕ → ℝ) (u η : ℝ) (n : ℕ)
    (hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1) (hu : -1 ≤ u ∧ u ≤ 1) (hη : 0 < η)
    (hv : ∀ t < n, |v t| ≤ 1)
    (hstep : ∀ t < n, x (t + 1) = project (x t - η * v t))
    (hsupport : ∀ t < n, δ t ≤ v t * (x t - u)) :
    (∑ t ∈ range n, δ t) ≤ 2 / η + (n : ℝ) * η / 2 := by
  have hd : |x 0 - u| ≤ 2 := abs_le.mpr ⟨by linarith [hx0.1, hu.2],
    by linarith [hx0.2, hu.1]⟩
  have hinit : (x 0 - u)^2 ≤ 4 := by
    have hs := sq_le_sq.mpr (show |x 0 - u| ≤ |(2 : ℝ)| by simpa using hd)
    norm_num at hs
    exact hs
  have hvsum : (∑ t ∈ range n, (v t)^2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ t ∈ range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        simpa using sq_le_sq.mpr
          (show |v t| ≤ |(1 : ℝ)| by simpa using hv t (Finset.mem_range.mp ht))
      _ = _ := by simp
  calc
    _ ≤ _ := diagonal_regret_telescope x v δ u η n hu hη hstep hsupport
    _ ≤ 4 / (2 * η) + (η / 2) * (n : ℝ) :=
      add_le_add (div_le_div_of_nonneg_right (by linarith [sq_nonneg (x n - u)]) (by positivity))
        (mul_le_mul_of_nonneg_left hvsum (by positivity))
    _ = _ := by ring

/-- The optimized announced-interval step with (n>0) and memory cap (M). -/
noncomputable def tunedStep (n M : ℕ) : ℝ :=
  2 / Real.sqrt ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1)))

theorem tunedStep_pos {n : ℕ} (hn : 0 < n) (M : ℕ) : 0 < tunedStep n M := by
  unfold tunedStep
  positivity

theorem tunedStep_cost {n : ℕ} (hn : 0 < n) (M : ℕ) :
    2 / tunedStep n M +
      tunedStep n M * ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) / 2 =
    2 * Real.sqrt ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) := by
  let A : ℝ := (n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsq : (Real.sqrt A)^2 = A := Real.sq_sqrt hA.le
  change 2 / (2 / Real.sqrt A) + (2 / Real.sqrt A) * A / 2 = 2 * Real.sqrt A
  field_simp [ne_of_gt hs]
  nlinarith only [hsq]

/-- The choice `tunedStep` minimizes the scalar regret upper bound. -/
theorem tunedStep_minimizes {n : ℕ} (hn : 0 < n) (M : ℕ) {η : ℝ} (hη : 0 < η) :
    2 / tunedStep n M +
        tunedStep n M * ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) / 2 ≤
      2 / η + η * ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) / 2 := by
  let A : ℝ := (n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  rw [tunedStep_cost hn M]
  change 2 * Real.sqrt A ≤ 2 / η + η * A / 2
  apply (le_of_mul_le_mul_right _ (show 0 < 2 * η by positivity))
  have hs : (Real.sqrt A)^2 = A := Real.sq_sqrt hA.le
  have hprod : (2 / η + η * A / 2) * (2 * η) = 4 + η^2 * A := by
    field_simp [ne_of_gt hη]
    ring
  rw [hprod]
  have hsq : 0 ≤ (η * Real.sqrt A - 2)^2 := sq_nonneg _
  have hscaled : η^2 * (Real.sqrt A)^2 = η^2 * A := by rw [hs]
  nlinarith only [hsq, hscaled]

/-- Combining diagonal regret with the two history charges yields the report's explicit rate. -/
theorem announced_regret_le (x v δ : ℕ → ℝ) (u regret incoming internal : ℝ) (n M : ℕ)
    (hn : 0 < n) (hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1) (hu : -1 ≤ u ∧ u ≤ 1)
    (hv : ∀ t < n, |v t| ≤ 1)
    (hstep : ∀ t < n, x (t + 1) = project (x t - tunedStep n M * v t))
    (hsupport : ∀ t < n, δ t ≤ v t * (x t - u))
    (hdecomp : regret ≤ (∑ t ∈ range n, δ t) + incoming + internal)
    (hincoming : incoming ≤ (M : ℝ) * ((M : ℝ) + 1))
    (hinternal : internal ≤ (n : ℝ) * tunedStep n M * ((M : ℝ) * ((M : ℝ) + 1)) / 2) :
    regret ≤ (M : ℝ) * ((M : ℝ) + 1) +
      2 * Real.sqrt ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) := by
  have hdiag := diagonal_regret_le x v δ u (tunedStep n M) n hx0 hu (tunedStep_pos hn M)
    hv hstep hsupport
  linarith [tunedStep_cost hn M]

/-- The square-root term is at most the usual linear dependence on the memory cap. -/
theorem announced_rate_simplification (n M : ℕ) :
    Real.sqrt ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) ≤
      (1 + (M : ℝ)) * Real.sqrt n := by
  have hM : (0 : ℝ) ≤ M := by positivity
  have h : 1 + (M : ℝ) * ((M : ℝ) + 1) ≤ (1 + (M : ℝ))^2 := by nlinarith
  calc
    _ ≤ Real.sqrt ((n : ℝ) * (1 + (M : ℝ))^2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity))
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      ring

private lemma sum_lags (M : ℕ) :
    (∑ j ∈ Icc 1 M, (j : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [← Nat.Ico_succ_right, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1),
      Nat.Ico_succ_right, ih]
    push_cast
    ring

/-- The pre-interval history bound counts only lags that reach before local round zero. -/
theorem incoming_charge_le (memory : ℕ → ℕ) (n M : ℕ)
    (hmem : ∀ t < n, memory t ≤ M) :
    2 * (∑ t ∈ range n, ((memory t - t : ℕ) : ℝ)) ≤ (M : ℝ) * ((M : ℝ) + 1) := by
  have hsum :
      (∑ t ∈ range M, ((M - t : ℕ) : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    calc
      _ = ∑ t ∈ range M, ((M - (M - 1 - t) : ℕ) : ℝ) :=
        (Finset.sum_range_reflect (fun k ↦ ((M - k : ℕ) : ℝ)) M).symm
      _ = ∑ t ∈ range M, ((t + 1 : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro t ht
        have hlt := Finset.mem_range.mp ht
        exact_mod_cast (show M - (M - 1 - t) = t + 1 by omega)
      _ = ∑ j ∈ Icc 1 M, (j : ℝ) := by
        simpa [Nat.Ico_zero_eq_range, Nat.Ico_succ_right] using
          (Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ)) 0 M 1)
      _ = _ := sum_lags M
  have hbound :
      (∑ t ∈ range n, ((memory t - t : ℕ) : ℝ)) ≤ ∑ t ∈ range M, ((M - t : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ t ∈ range n, ((M - t : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        exact_mod_cast Nat.sub_le_sub_right (hmem t (Finset.mem_range.mp ht)) t
      _ ≤ _ := by
        by_cases hnM : n ≤ M
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnM)
            (fun _ _ _ ↦ by positivity)
        · have hMn : M ≤ n := by omega
          apply le_of_eq
          symm
          apply Finset.sum_subset (Finset.range_mono hMn)
          intro t ht htM
          have hMt : M ≤ t := by
            simp only [Finset.mem_range, not_lt] at htM
            exact htM
          simp [Nat.sub_eq_zero_of_le hMt]
  rw [hsum] at hbound
  linarith

/-- Each in-interval lag costs at most its lag length times the step size, giving the
triangular charge per loss round. -/
theorem internal_charge_le (x v : ℕ → ℝ) (memory : ℕ → ℕ) (n M : ℕ) (η : ℝ)
    (hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1) (hη : 0 ≤ η)
    (hv : ∀ t < n, |v t| ≤ 1) (hmem : ∀ t < n, memory t ≤ M)
    (hstep : ∀ t < n, x (t + 1) = project (x t - η * v t)) :
    (∑ t ∈ range n, ∑ j ∈ Icc 1 (min (memory t) t), |x (t - j) - x t|) ≤
      (n : ℝ) * η * ((M : ℝ) * ((M : ℝ) + 1)) / 2 := by
  have hfeasible (t : ℕ) (ht : t ≤ n) : -1 ≤ x t ∧ x t ≤ 1 := by
    cases t with
    | zero => exact hx0
    | succ t =>
      rw [hstep t (by omega)]
      exact project_mem _
  have hmove (t : ℕ) (ht : t < n) : |x (t + 1) - x t| ≤ η := by
    rw [hstep t ht]
    exact step_movement_le (hfeasible t ht.le) (hv t ht) hη
  calc
    _ ≤ ∑ t ∈ range n, η * ((M : ℝ) * ((M : ℝ) + 1) / 2) := by
      apply Finset.sum_le_sum
      intro t ht
      have htn := Finset.mem_range.mp ht
      calc
        _ ≤ ∑ j ∈ Icc 1 (min (memory t) t), η * (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjt : j ≤ t := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
          rw [← Real.dist_eq]
          calc
            _ ≤ ∑ s ∈ Ico (t - j) t, dist (x s) (x (s + 1)) :=
              dist_le_Ico_sum_dist x (Nat.sub_le _ _)
            _ ≤ ∑ s ∈ Ico (t - j) t, η := by
              apply Finset.sum_le_sum
              intro s hs
              rw [dist_comm, Real.dist_eq]
              exact hmove s (lt_trans (Finset.mem_Ico.mp hs).2 htn)
            _ = _ := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                show t - (t - j) = j by omega, mul_comm]
        _ ≤ ∑ j ∈ Icc 1 M, η * (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Icc_subset_Icc le_rfl (le_trans (min_le_left _ _) (hmem t htn)))
            (fun _ _ _ ↦ by positivity)
        _ = _ := by rw [← Finset.mul_sum, sum_lags]
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The announced-interval rate with the two memory charges discharged by their finite sums.
The loss-regret premise is the coordinate-wise reduction applied to the original histories. -/
theorem announced_regret_with_memory_le (x v δ : ℕ → ℝ) (memory : ℕ → ℕ)
    (u regret : ℝ) (n M : ℕ) (hn : 0 < n)
    (hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1) (hu : -1 ≤ u ∧ u ≤ 1)
    (hv : ∀ t < n, |v t| ≤ 1) (hmem : ∀ t < n, memory t ≤ M)
    (hstep : ∀ t < n, x (t + 1) = project (x t - tunedStep n M * v t))
    (hsupport : ∀ t < n, δ t ≤ v t * (x t - u))
    (hdecomp : regret ≤ (∑ t ∈ range n, δ t) +
      2 * (∑ t ∈ range n, ((memory t - t : ℕ) : ℝ)) +
      (∑ t ∈ range n, ∑ j ∈ Icc 1 (min (memory t) t), |x (t - j) - x t|)) :
    regret ≤ (M : ℝ) * ((M : ℝ) + 1) +
      2 * Real.sqrt ((n : ℝ) * (1 + (M : ℝ) * ((M : ℝ) + 1))) :=
  announced_regret_le x v δ u regret _ _ n M hn hx0 hu hv hstep hsupport hdecomp
    (incoming_charge_le memory n M hmem)
    (internal_charge_le x v memory n M (tunedStep n M) hx0 (tunedStep_pos hn M).le hv hmem hstep)

#print axioms project_nonexpansive
#print axioms diagonal_regret_telescope
#print axioms tunedStep_minimizes
#print axioms announced_regret_le
#print axioms announced_rate_simplification
#print axioms announced_regret_with_memory_le

end MovementRegret.AnnouncedInterval
