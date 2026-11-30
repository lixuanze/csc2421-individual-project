import Mathlib

/-!
# Threshold calculation for the moving-comparator bound

The statements verify the finite inequalities relating the online thresholds
to the subset benchmark. The threshold equations are inputs.
-/

open Finset

namespace MovementRegret.SchedulePathBudget

/-- The charge of one block at a positive threshold. -/
noncomputable def charge (length threshold : ℝ) : ℝ := min length (length ^ 2 / threshold)

/-- The summed charge for the first j blocks. -/
noncomputable def accumulatedCharge (length : ℕ → ℝ) (j : ℕ) (threshold : ℝ) : ℝ :=
  ∑ i ∈ range j, charge (length i) threshold

theorem charge_antitone {length old new : ℝ} (hold : 0 < old) (h : old ≤ new) :
    charge length new ≤ charge length old := by
  unfold charge
  exact min_le_min le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hold h)

theorem charge_rescale {length old new : ℝ} (hlen : 0 ≤ length)
    (hold : 0 < old) (h : old ≤ new) :
    (old / new) * charge length old ≤ charge length new := by
  have hnew : 0 < new := hold.trans_le h
  unfold charge
  rw [mul_min_of_nonneg _ _ (div_nonneg hold.le hnew.le)]
  apply min_le_min
  · have hone : old / new ≤ 1 := (div_le_one hnew).2 h
    nlinarith
  · apply le_of_eq
    field_simp
    ring

theorem threshold_mono {length : ℕ → ℝ} {j : ℕ} {p old new : ℝ}
    (hp : 0 < p) (hnew : 0 < new) (hlen : 0 ≤ length j)
    (hold_root : accumulatedCharge length j old = p * old)
    (hnew_root : accumulatedCharge length (j+1) new = p * new) :
    old ≤ new := by
  by_contra! h
  have hsum : accumulatedCharge length j old ≤ accumulatedCharge length j new :=
    sum_le_sum fun _ _ ↦ charge_antitone hnew h.le
  have hnext : accumulatedCharge length j new ≤ accumulatedCharge length (j+1) new := by
    simp only [accumulatedCharge, sum_range_succ]
    exact le_add_of_nonneg_right (le_min hlen (div_nonneg (sq_nonneg _) hnew.le))
  have hh := hsum.trans hnext
  rw [hold_root, hnew_root] at hh
  exact (not_le_of_gt (mul_lt_mul_of_pos_left h hp)) hh

theorem next_charge_le {length : ℕ → ℝ} {j : ℕ} {p old new : ℝ}
    (hp : 0 ≤ p) (hold : 0 < old) (hm : old ≤ new) (hlen : ∀ i, 0 ≤ length i)
    (hold_root : accumulatedCharge length j old = p * old)
    (hnew_root : accumulatedCharge length (j+1) new = p * new) :
    charge (length j) new ≤ 2 * p * (new - old) := by
  have hnew : 0 < new := hold.trans_le hm
  have hsum : (old / new) * accumulatedCharge length j old
      ≤ accumulatedCharge length j new := by
    simp only [accumulatedCharge, mul_sum]
    exact sum_le_sum fun i _ ↦ charge_rescale (hlen i) hold hm
  have happ : accumulatedCharge length (j+1) new =
      accumulatedCharge length j new + charge (length j) new :=
    sum_range_succ _ _
  have hscale : p * old * old / new ≤ accumulatedCharge length j new := by
    rw [hold_root] at hsum
    convert hsum using 1
    ring
  have hfirst : charge (length j) new ≤ p * new - p * old * old / new := by
    linarith
  apply hfirst.trans
  have hsquare : 0 ≤ p * (new - old)^2 := mul_nonneg hp (sq_nonneg _)
  have hsecond : p * new - p * old * old / new = (p * new^2 - p * old^2) / new := by
    field_simp
    ring
  rw [hsecond, div_le_iff₀ hnew]
  nlinarith

theorem total_charge_le {length threshold : ℕ → ℝ} {n : ℕ} {p : ℝ}
    (hp : 0 < p) (hstart : threshold 0 = 0)
    (hpos : ∀ j, 0 < threshold (j+1))
    (hlen : ∀ j, 0 ≤ length j)
    (hroot : ∀ j, accumulatedCharge length (j+1) (threshold (j+1)) =
      p * threshold (j+1)) :
    (∑ j ∈ range n, charge (length j) (threshold (j+1))) ≤ 2 * p * threshold n := by
  induction n with
  | zero => simp [hstart]
  | succ n ih =>
    rw [sum_range_succ]
    have hstep : charge (length n) (threshold (n+1)) ≤
        2 * p * (threshold (n+1) - threshold n) := by
      cases n with
      | zero =>
        have h := hroot 0
        simp [accumulatedCharge] at h
        rw [h, hstart, sub_zero]
        nlinarith [mul_nonneg hp.le (hpos 0).le]
      | succ m =>
        have hm := threshold_mono hp (hpos (m+1)) (hlen (m+1)) (hroot m) (hroot (m+1))
        exact next_charge_le hp.le (hpos m) hm hlen (hroot m) (hroot (m+1))
    linarith

/-- A lower bound on every subset objective in the moving-comparator theorem. -/
theorem threshold_le_split {p threshold mass selected : ℝ}
    (hp : 0 ≤ p) (ht : 0 < threshold) (hmass : 0 ≤ mass) (hselected : 0 ≤ selected)
    (hrootBound : p * threshold ≤ selected + mass / threshold) :
    p * threshold ≤ selected + Real.sqrt (p * mass) := by
  have hsq := Real.sq_sqrt (mul_nonneg hp hmass)
  have hs : 0 ≤ Real.sqrt (p * mass) := Real.sqrt_nonneg _
  by_cases hlarge : p * threshold^2 ≤ mass
  · have hmul := mul_le_mul_of_nonneg_left hlarge hp
    have hroot := mul_nonneg hp ht.le
    nlinarith
  · have hsmall : mass / threshold ≤ Real.sqrt (p * mass) := by
      have hdiv := div_nonneg hmass ht.le
      have hmass' : mass * mass ≤ p * (threshold * threshold) * mass := by
        have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) hmass
        nlinarith
      have hmul : (mass / threshold)^2 * threshold^2 ≤
          (Real.sqrt (p * mass))^2 * threshold^2 := by
        rw [hsq]
        convert hmass' using 1
        · field_simp
          ring
        · ring
      exact le_of_not_gt fun hh ↦ (not_lt_of_ge hmul)
        (mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos ht))
    linarith

end MovementRegret.SchedulePathBudget
