import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Fee clipping in the Euclidean price-notice extension. The played path holds
at a fee above the cap and otherwise takes the current auxiliary decision. -/

namespace CSC2421.SharpVectorNotice

open Finset
open scoped RealInnerProductSpace

/-- Fee `p (t+1)` is charged on the edge from round `t` to round `t+1`. -/
noncomputable def held {E : Type*} (H : ℝ) (p : ℕ → ℝ) (y : ℕ → E) : ℕ → E
  | 0 => y 0
  | t+1 => if p (t+1) ≤ H then y (t+1) else held H p y t

section Metric
variable {E : Type*} [PseudoMetricSpace E]

private theorem step (H : ℝ) (hH : 0 ≤ H) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (y : ℕ → E) (t : ℕ) :
    p (t+1) * dist (held H p y t) (held H p y (t+1)) +
        H * dist (held H p y (t+1)) (y (t+1)) ≤
      min (p (t+1)) H * dist (y t) (y (t+1)) + H * dist (held H p y t) (y t) := by
  by_cases h : p (t+1) ≤ H
  · simp only [held, if_pos h, dist_self, mul_zero, add_zero, min_eq_left h]
    have htri := dist_triangle (held H p y t) (y t) (y (t+1))
    have hprice := mul_le_mul_of_nonneg_right h (dist_nonneg (x := held H p y t) (y := y t))
    linarith only [mul_le_mul_of_nonneg_left htri (hp (t+1)), hprice]
  · simp only [held, if_neg h, dist_self, mul_zero, zero_add, min_eq_right (le_of_not_ge h)]
    linarith only [mul_le_mul_of_nonneg_left
      (dist_triangle (held H p y t) (y t) (y (t+1))) hH]

/-- True movement on every prefix, plus the cost of catching up at the cap, fits
inside the auxiliary path's movement at clipped fees. -/
theorem movement_prefix (H : ℝ) (hH : 0 ≤ H) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (y : ℕ → E) (n : ℕ) :
    (∑ t ∈ range n, p (t+1) * dist (held H p y t) (held H p y (t+1))) +
      H * dist (held H p y n) (y n) ≤
      ∑ t ∈ range n, min (p (t+1)) H * dist (y t) (y (t+1)) := by
  induction n with
  | zero => simp [held]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith only [ih, step H hH p hp y n]

private theorem cheap_movement (H M : ℝ) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (y : ℕ → E) (a n : ℕ)
    (hcheap : ∀ i < n, p (a+i+1) ≤ M ∧ p (a+i+1) ≤ H) :
    (∑ i ∈ range n, p (a+i+1) * dist (held H p y (a+i)) (held H p y (a+i+1))) +
        M * dist (held H p y (a+n)) (y (a+n)) ≤
      (∑ i ∈ range n, min (p (a+i+1)) H * dist (y (a+i)) (y (a+i+1))) +
        M * dist (held H p y a) (y a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ⟨hm,hh⟩ := hcheap n (Nat.lt_succ_self _)
    have he : held H p y (a+n+1) = y (a+n+1) := by simp [held, hh]
    have hi := ih (fun i hi ↦ hcheap i (by omega))
    rw [sum_range_succ, sum_range_succ, Nat.add_succ a n, he, dist_self, mul_zero, add_zero,
      min_eq_left hh]
    have htri := dist_triangle (held H p y (a+n)) (y (a+n)) (y (a+n+1))
    have hpM := mul_le_mul_of_nonneg_right hm (dist_nonneg (x := held H p y (a+n)) (y := y (a+n)))
    linarith only [hi, mul_le_mul_of_nonneg_left htri (hp (a+n+1)), hpM]

end Metric

/-- On a window with no above-cap internal fee, the auxiliary linear score uses
the supporting gradients at the points actually played. The only possible excess
is the mismatch at the first decision, priced by its gradient norm and the local
fee bound `M`. The statement includes singleton windows. -/
theorem cheap_window {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H M : ℝ) (hM : 0 ≤ M) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (y h : ℕ → E) (f : ℕ → E → ℝ) (u : E) (a n : ℕ)
    (hcheap : ∀ i < n, p (a+i+1) ≤ M ∧ p (a+i+1) ≤ H)
    (hsub : ∀ i ≤ n, f (a+i) (held H p y (a+i)) - f (a+i) u ≤
      ⟪h (a+i), held H p y (a+i)-u⟫) :
    (∑ i ∈ range (n+1), (f (a+i) (held H p y (a+i)) - f (a+i) u)) +
      (∑ i ∈ range n, p (a+i+1) * dist (held H p y (a+i)) (held H p y (a+i+1))) ≤
    (∑ i ∈ range (n+1), ⟪h (a+i), y (a+i)-u⟫) +
      (∑ i ∈ range n, min (p (a+i+1)) H * dist (y (a+i)) (y (a+i+1))) +
      (‖h a‖+M) * dist (held H p y a) (y a) := by
  have tail : (∑ i ∈ range n, (f (a+(i+1)) (held H p y (a+(i+1))) - f (a+(i+1)) u)) ≤
      ∑ i ∈ range n, ⟪h (a+(i+1)), y (a+(i+1))-u⟫ := by
    apply sum_le_sum
    intro i hi
    have hii := mem_range.mp hi
    have he : held H p y (a+(i+1)) = y (a+(i+1)) := by
      rw [Nat.add_succ]; simp [held, (hcheap _ hii).2]
    simpa only [he] using hsub (i+1) (by omega)
  have first := hsub 0 (Nat.zero_le n)
  simp only [Nat.add_zero] at first
  have add : held H p y a - u = (held H p y a-y a)+(y a-u) := by abel
  rw [add, inner_add_right] at first
  have hcs := real_inner_le_norm (h a) (held H p y a-y a)
  rw [← dist_eq_norm] at hcs
  have hm := cheap_movement H M p hp y a n hcheap
  have hn := mul_nonneg hM (dist_nonneg (x := held H p y (a+n)) (y := y (a+n)))
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.add_zero]
  linarith only [tail, first, hcs, hm, hn]

/-- Waiting vectors can charge at most `K` copies of the true movement on a window.
The queue supplies the source and delivery indices, the number waiting on each edge,
and the fee comparisons. The geometric loss transfer itself is dimension free. -/
theorem delayed_vectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x h : ℕ → E) (u : E) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (a b K : ℕ) (matched : Finset ℕ) (due : ℕ → ℕ)
    (htime : ∀ s ∈ matched, a ≤ s ∧ s ≤ due s ∧ due s ≤ b)
    (hfee : ∀ s ∈ matched, ∀ t ∈ Ico s (due s), ‖h s‖ ≤ p (t+1))
    (hcount : ∀ t ∈ Ico a b, (matched.filter (fun s ↦ s ≤ t ∧ t < due s)).card ≤ K) :
    (∑ s ∈ matched, (⟪h s, x s-u⟫ - ⟪h s, x (due s)-u⟫)) ≤
      K * ∑ t ∈ Ico a b, p (t+1) * dist (x t) (x (t+1)) := by
  classical
  let c := fun t : ℕ ↦ p (t+1) * dist (x t) (x (t+1))
  have one (s : ℕ) (hs : s ∈ matched) :
      ⟪h s, x s-u⟫ - ⟪h s, x (due s)-u⟫ ≤
      ∑ t ∈ Ico a b, (if s ≤ t ∧ t < due s then c t else 0) := by
    obtain ⟨ha,hforward,hb⟩ := htime _ hs
    have eq : (Ico a b).filter (fun t ↦ s ≤ t ∧ t < due s) = Ico s (due s) := by
      ext t; simp only [mem_filter, mem_Ico]; omega
    rw [← sum_filter, eq, ← inner_sub_right, sub_sub_sub_cancel_right]
    calc
      _ ≤ ‖h s‖ * dist (x s) (x (due s)) := by
        rw [dist_eq_norm]; exact real_inner_le_norm _ _
      _ ≤ ‖h s‖ * ∑ t ∈ Ico s (due s), dist (x t) (x (t+1)) :=
        mul_le_mul_of_nonneg_left (dist_le_Ico_sum_dist x hforward) (norm_nonneg _)
      _ ≤ ∑ t ∈ Ico s (due s), c t := by
        rw [mul_sum]
        exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hfee s hs t ht) dist_nonneg
  calc
    _ ≤ ∑ s ∈ matched, ∑ t ∈ Ico a b, (if s ≤ t ∧ t < due s then c t else 0) :=
      sum_le_sum one
    _ = ∑ t ∈ Ico a b, ∑ s ∈ matched, (if s ≤ t ∧ t < due s then c t else 0) :=
      sum_comm
    _ ≤ (K:ℝ) * ∑ t ∈ Ico a b, c t := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount t ht)
        (mul_nonneg (hp _) dist_nonneg)

end CSC2421.SharpVectorNotice
