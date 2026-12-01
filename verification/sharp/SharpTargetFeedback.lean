import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Feedback for consecutive targets in the sharp fifth-root learner

Positions use zero-based indices: group `j` interpolates from target `j` to target `j+1`.
Sum over lengths to include single-group intervals without a separate endpoint convention.
-/

namespace CSC2421.SharpTargetFeedback

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Split one block's linearized regret exactly between its two target predictions. -/
theorem split_block (g x y u : E) (s : ℝ) :
    ⟪g, ((1 - s) • x + s • y) - u⟫_ℝ =
      ⟪(1 - s) • g, x - u⟫_ℝ + ⟪s • g, y - u⟫_ℝ := by
  simp only [inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The exact regret on a group of blocks, with gradients aggregated for each target. -/
theorem split_group {ι : Type*} (S : Finset ι) (g : ι → E) (s : ι → ℝ) (x y u : E) :
    (∑ i ∈ S, ⟪g i, ((1 - s i) • x + s i • y) - u⟫_ℝ) =
      ⟪∑ i ∈ S, (1 - s i) • g i, x - u⟫_ℝ + ⟪∑ i ∈ S, s i • g i, y - u⟫_ℝ := by
  simp only [split_block, Finset.sum_add_distrib, sum_inner]

/-- Either aggregated part is bounded by the group's mass for fractions in the unit interval. -/
theorem weighted_gradient_norm {ι : Type*} (S : Finset ι) (g : ι → E) (s w : ι → ℝ)
    (hs : ∀ i ∈ S, s i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i ∈ S, ‖g i‖ ≤ w i) :
    ‖∑ i ∈ S, s i • g i‖ ≤ ∑ i ∈ S, w i := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs i hi).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs i hi).2).trans (hg i hi)

/-- Across nonempty consecutive complete groups there are two edge terms. All others use
the feedback of the preceding group plus the feedback of the following group. -/
theorem split_window (L R z : ℕ → E) (u : E) (a n : ℕ) :
    (∑ t ∈ Finset.range (n + 1), (⟪L (a + t), z (a + t) - u⟫_ℝ +
      ⟪R (a + t), z (a + t + 1) - u⟫_ℝ)) =
      ⟪L a, z a - u⟫_ℝ +
      (∑ t ∈ Finset.range n, ⟪R (a + t) + L (a + t + 1), z (a + t + 1) - u⟫_ℝ) +
      ⟪R (a + n), z (a + n + 1) - u⟫_ℝ := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    rw [ih, Finset.sum_range_succ]
    simp only [inner_add_left, Nat.add_succ]
    ring

/-- Sum the actual interpolated block scores over complete groups on a window. The first and
last targets are charged separately, and every interior target receives its two group terms. -/
theorem physical_window {ι : Type*} (blocks : ℕ → Finset ι) (g : ℕ → ι → E)
    (s : ℕ → ι → ℝ) (z : ℕ → E) (u : E) (a n : ℕ) :
    let L := fun j ↦ ∑ i ∈ blocks j, (1 - s j i) • g j i
    let R := fun j ↦ ∑ i ∈ blocks j, s j i • g j i
    (∑ t ∈ Finset.range (n + 1), ∑ i ∈ blocks (a + t),
      ⟪g (a + t) i, (1 - s (a + t) i) • z (a + t) +
        s (a + t) i • z (a + t + 1) - u⟫_ℝ) =
      ⟪L a, z a - u⟫_ℝ +
      (∑ t ∈ Finset.range n, ⟪R (a + t) + L (a + t + 1), z (a + t + 1) - u⟫_ℝ) +
      ⟪R (a + n), z (a + n + 1) - u⟫_ℝ := by
  dsimp only
  simp_rw [split_group]
  exact split_window (fun j ↦ ∑ i ∈ blocks j, (1 - s j i) • g j i)
    (fun j ↦ ∑ i ∈ blocks j, s j i • g j i) z u a n

omit [InnerProductSpace ℝ E] in
/-- The two groups supplying one target give its announced gradient-norm bound. -/
theorem adjacent_feedback_norm (left right : E) (w w' : ℝ)
    (hl : ‖left‖ ≤ w) (hr : ‖right‖ ≤ w') : ‖left + right‖ ≤ w + w' :=
  (norm_add_le _ _).trans (add_le_add hl hr)

/-- At same-parity target visits, both groups supplying the earlier feedback have ended. -/
theorem feedback_ready {j next : ℕ} (hlt : j < next) (hp : j % 2 = next % 2) :
    j + 1 < next := by omega

/-- A chronological subsequence, such as one bin of one parity, meets a group window
in consecutive positions on its own clock. -/
theorem subsequence_between {index : ℕ → ℕ} (hm : Monotone index)
    {a b l t r : ℕ} (hl : a ≤ index l) (hr : index r ≤ b) (hlt : l ≤ t) (htr : t ≤ r) :
    index t ∈ Set.Icc a b := ⟨hl.trans (hm hlt), (hm htr).trans hr⟩

/-- The sum of adjacent energies has multiplicity at most two on a complete-group window. -/
theorem adjacent_energy_overlap (energy : ℕ → ℝ) (h : ∀ j, 0 ≤ energy j) (a n : ℕ) :
    (∑ t ∈ Finset.range n, (energy (a + t) + energy (a + t + 1))) ≤
      2 * ∑ t ∈ Finset.range (n + 1), energy (a + t) := by
  have hid : (∑ t ∈ Finset.range n, (energy (a + t) + energy (a + t + 1))) +
      energy a + energy (a + n) = 2 * ∑ t ∈ Finset.range (n + 1), energy (a + t) := by
    induction n with
    | zero => simp; ring
    | succ n ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.add_succ] at *
      linarith
  linarith [h a, h (a + n)]

end CSC2421.SharpTargetFeedback
