import SharpNoticeQueue
import SharpVectorNotice

/-! Window loss transfer for the concrete dyadic queue. Imported and still-waiting
sources each cost at most the number of pending levels, for diameter one. -/

namespace CSC2421.SharpNoticeQueue

open Finset CSC2421.DelayedMovement CSC2421.DelaySchedule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regroup recorded inner products by their actual delivery times. The delayed loss
plus the enlarged movement cost pays for the original score on every window. -/
theorem delay_comparison {p : ℕ → ℝ} {h : ℕ → E} {T a b : ℕ}
    (input : BoundedInput p (fun s ↦ ‖h s‖) T) (hp : ∀ t, 0 ≤ p t)
    (y : ℕ → E) (u : E) (hy : ∀ t ≤ T, dist (y t) u ≤ 1) (hab : a ≤ b) (hb : b ≤ T) :
    (∑ s ∈ Icc a b, ⟪h s, y s-u⟫) + (∑ t ∈ Ico a b, p (t+1) * dist (y t) (y (t+1))) ≤
      (∑ t ∈ Ico a b, ⟪gradient p h T input.terminal t, y t-u⟫) +
      ((levelCount T : ℝ)+1) * (∑ t ∈ Ico a b, p (t+1) * dist (y t) (y (t+1))) +
      2 * (levelCount T : ℝ) := by
  classical
  let r := release p (fun s ↦ ‖h s‖) T input.terminal
  let K := levelCount T
  have rule := release_rule p (fun s ↦ ‖h s‖) T input.terminal
  have forward (s : ℕ) (hs : s ≤ T) : s < r s := rule.after s hs
  have norm_bound (s : ℕ) (hs : s ≤ T) : ‖h s‖ ≤ 1 := by
    simpa only [abs_norm] using input.slope_le s hs
  have score (s k : ℕ) (hs : s ≤ T) (hk : k ≤ T) : |⟪h s, y k-u⟫| ≤ 1 := by
    have hdiam : ‖y k-u‖ ≤ 1 := by simpa only [dist_eq_norm] using hy k hk
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (norm_bound s hs) hdiam (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have htime (s : ℕ) (hs : s ∈ matchedSources r a b) :
      a ≤ s ∧ s ≤ r s - 1 ∧ r s - 1 ≤ b := by
    simp only [matchedSources, mem_filter, mem_Icc] at hs
    have := forward s (by omega)
    omega
  have hfee (s : ℕ) (hs : s ∈ matchedSources r a b) (t : ℕ) (ht : t ∈ Ico s (r s - 1)) :
      ‖h s‖ ≤ p (t+1) := by
    simp only [matchedSources, mem_filter, mem_Icc, mem_Ico] at hs ht
    have hlow := (threshold_bounds p (fun s ↦ ‖h s‖) T s (hp s)).1
    simp only [abs_norm] at hlow
    have hsT : s ≤ T := by omega
    have hwait : threshold p (fun s ↦ ‖h s‖) T s < p (t+1) :=
      rule.waiting s hsT _ (by omega) (show t+1 < r s by omega)
    linarith [hp s, floorTerm_pos T]
  have hcount (t : ℕ) (ht : t ∈ Ico a b) :
      ((matchedSources r a b).filter (fun s ↦ s ≤ t ∧ t < r s - 1)).card ≤ K := by
    apply (card_le_card (t := pending r t) _).trans
      (concrete_pending_card_le input ((mem_Ico.mp ht).2.le.trans hb))
    intro s hs
    simp only [pending, mem_filter, mem_range] at hs ⊢
    omega
  have lag := SharpVectorNotice.delayed_vectors y h u p hp a b K (matchedSources r a b)
    (fun s ↦ r s - 1) htime hfee hcount
  rw [sum_sub_distrib] at lag
  obtain ⟨_,_,himp,hpost⟩ := queue_sizes input hab hb
  have post : (∑ s ∈ postponedSources r a b, ⟪h s, y s-u⟫) ≤ K := by
    calc
      _ ≤ ∑ _s ∈ postponedSources r a b, (1 : ℝ) := by
        apply sum_le_sum
        intro s hs
        simp only [postponedSources, mem_filter, mem_Icc] at hs
        exact (le_abs_self _).trans (score _ _ (by omega) (by omega))
      _ = ((postponedSources r a b).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hpost
  have imp : -(∑ s ∈ importedSources r a b, ⟪h s, y (r s-1)-u⟫) ≤ K := by
    calc
      _ = ∑ s ∈ importedSources r a b, -⟪h s, y (r s-1)-u⟫ := sum_neg_distrib.symm
      _ ≤ ∑ _s ∈ importedSources r a b, (1 : ℝ) := by
        apply sum_le_sum
        intro s hs
        simp only [importedSources, deliveredSources, mem_filter, mem_range] at hs
        exact (neg_le_abs _).trans (score _ _ (by omega) (by omega))
      _ = ((importedSources r a b).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast himp
  have source := sum_sources_split r (fun s ↦ ⟪h s,y s-u⟫) a b
  have delivered : (∑ t ∈ Ico a b, ⟪gradient p h T input.terminal t,y t-u⟫) =
      (∑ s ∈ matchedSources r a b, ⟪h s,y (r s-1)-u⟫) +
      ∑ s ∈ importedSources r a b, ⟪h s,y (r s-1)-u⟫ := by
    change (∑ t ∈ Ico a b, ⟪∑ s ∈ batch r t, h s, y t-u⟫) = _
    simp_rw [sum_inner]
    rw [sum_batches_eq_delivered rule (fun t s ↦ ⟪h s,y t-u⟫) hb]
    exact sum_delivered_split rule _ hb
  rw [source, delivered, add_mul, one_mul]
  change _ ≤ _ + ((K : ℝ) * _ + _) + 2 * (K : ℝ)
  linarith only [lag, post, imp]

end CSC2421.SharpNoticeQueue
