import SharpNoticeEnergy
import SharpNoticeQueueTransfer

/-! The queue reduction from a normalized outgoing learner to a capped local window. -/

namespace CSC2421.SharpNoticeEnergyCapped

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The given outgoing learner uses subgradients of norm at most one after normalization.
This follows from the actual queue, and includes the terminal batch. -/
theorem normalized_gradient {p : ℕ → ℝ} {h : ℕ → E} {T t : ℕ}
    (input : DelaySchedule.BoundedInput p (fun s ↦ ‖h s‖) T) (ht : t ≤ T) :
    let Q := (DelaySchedule.levelCount T : ℝ) + 1
    ‖Q⁻¹ • SharpNoticeQueue.gradient p h T input.terminal t‖ ≤ 1 := by
  intro Q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hQ), inv_mul_eq_div,
    div_le_one hQ]
  have hb := SharpNoticeEnergy.batch_domination p h T input.terminal t
  have hs := DelaySchedule.gradient_bound input ht
  exact (hb.trans ((le_abs_self _).trans hs)).trans (by dsimp [Q]; linarith)

/-- The original capped window score, including its first loss, is bounded by the energy of
its internal edges. The sole algorithmic bound required is the auxiliary learner's outgoing
regret on the reduced window with price `p` and the concrete released feedback `g/Q`. -/
theorem capped_window {p : ℕ → ℝ} {h : ℕ → E} {T a b : ℕ}
    (input : DelaySchedule.BoundedInput p (fun s ↦ ‖h s‖) T) (hp : ∀ s, 0 ≤ p s)
    (y : ℕ → E) (u : E) (hy : ∀ t ≤ T, dist (y t) u ≤ 1)
    (hab : a ≤ b) (hb : b ≤ T) {M : ℝ} (hM : 0 ≤ M) (hloc : ∀ s ∈ Ioc a b, p s ≤ M)
    {C L : ℝ} (hC : 1 ≤ C) (hKL : (DelaySchedule.levelCount T : ℝ) ≤ L) :
    let Q := (DelaySchedule.levelCount T : ℝ)+1
    let g := SharpNoticeQueue.gradient p h T input.terminal
    let v := fun t ↦ Q⁻¹ • g t
    let A := ∑ t ∈ Ico a b, (⟪v t,y t-u⟫ + p (t+1)*dist (y t) (y (t+1)))
    let Vaux := ∑ t ∈ Ico a b, (‖v t‖^2 + p (t+1)*‖v t‖)
    A ≤ C*(L*(1+M)+Real.sqrt (L*Vaux)+1) →
    (∑ s ∈ Icc a b, ⟪h s,y s-u⟫) + (∑ t ∈ Ico a b, p (t+1)*dist (y t) (y (t+1))) ≤
      12*C*(L^2*(1+M) + L*Real.sqrt (∑ s ∈ Ioc a b, (‖h s‖^2 + p s*‖h s‖))) := by
  intro Q g v A Vaux hA
  apply SharpNoticeEnergy.scaled_interval_bound input hab hb hM hloc hC hKL (A := A) _ hA
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have heq := SharpNoticeEnergy.scaled_cost g y u p hQ a b
  change Q*A = _ at heq
  rw [sum_add_distrib] at heq
  have hm : (∑ t ∈ Ico a b, Q*p (t+1)*dist (y t) (y (t+1))) =
      Q * ∑ t ∈ Ico a b, p (t+1)*dist (y t) (y (t+1)) := by
    simp only [mul_assoc, mul_sum]
  rw [hm] at heq
  have hd := SharpNoticeQueue.delay_comparison input hp y u hy hab hb
  change _ ≤ (∑ t ∈ Ico a b, ⟪g t, y t-u⟫) +
    Q * (∑ t ∈ Ico a b, p (t+1)*dist (y t) (y (t+1))) + _ at hd
  rw [← heq] at hd
  exact hd.trans (le_add_of_nonneg_right (by norm_num))

end CSC2421.SharpNoticeEnergyCapped
