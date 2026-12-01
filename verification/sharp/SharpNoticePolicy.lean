import SharpNoticeEnergyCapped
import SharpNoticeUnits

/-! The causal composition in Appendix G, from an outgoing learner on the normalized domain
to a learner for unbounded fees and convex losses in the original units. -/
namespace CSC2421.SharpNoticePolicy

open Finset SharpNoticeUncap SharpNoticeUnits
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last physical index is T. The free terminal edge flushes the queue. -/
def capped (p : ℕ → ℝ) (T s : ℕ) : ℝ := if s ≤ T then min (p s) (T+1) else 0

theorem terminal (p : ℕ → ℝ) (T : ℕ) : capped p T (T+1) = 0 := by simp [capped]

private theorem cap_nonnegative {p : ℕ → ℝ} (hn : ∀ s, 0 ≤ p s) (T s : ℕ) :
    0 ≤ capped p T s := by
  unfold capped; split_ifs
  · exact le_min (hn _) (by positivity)
  · rfl

private theorem cap_bounded (p : ℕ → ℝ) (T s : ℕ) : capped p T s ≤ (T:ℝ)+1 := by
  unfold capped; split_ifs
  · exact min_le_right _ _
  · positivity

omit [InnerProductSpace ℝ E] in
private theorem legal {p : ℕ → ℝ} (hp : ∀ s, 0 ≤ p s) {T : ℕ} {h : ℕ → E}
    (hh : ∀ t ≤ T, ‖h t‖ ≤ 1) : DelaySchedule.BoundedInput (capped p T) (fun s ↦ ‖h s‖) T where
  nonneg s _ := cap_nonnegative hp T s
  price_le s _ := (cap_bounded p T s).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) T, sq_nonneg (T:ℝ)])
  slope_le s hs := by simpa only [abs_norm] using hh s hs
  terminal := terminal p T

def feedback (p : ℕ → ℝ) (h : ℕ → E) (T t : ℕ) : E :=
  if t ≤ T then ((DelaySchedule.levelCount T : ℝ)+1)⁻¹ •
    SharpNoticeQueue.gradient (capped p T) h T (terminal p T) t else 0

theorem feedback_bound {p : ℕ → ℝ} (hp : ∀ s, 0 ≤ p s) {h : ℕ → E} {T : ℕ}
    (hh : ∀ t ≤ T, ‖h t‖ ≤ 1) (t : ℕ) : ‖feedback p h T t‖ ≤ 1 := by
  unfold feedback; split_ifs with ht
  · exact SharpNoticeEnergyCapped.normalized_gradient (legal hp hh) ht
  · simp

/-- The outgoing interface requires the terminal fee convention and the actual gradient bound.
The update on the edge leaving the interval is included. -/
structure Outgoing (d : SharpLearner.Domain E) (T : ℕ) (L C : ℝ) (A : Policy E) : Prop where
  notice : ∀ p p' h h' t, t ≤ T → (∀ s ≤ t+1, p s = p' s) →
    (∀ s < t, h s = h' s) → A p h t = A p' h' t
  feasible : ∀ (p : ℕ → ℝ) (h : ℕ → E), (∀ s, 0 ≤ p s) → (∀ s, p s ≤ (T:ℝ)+1) →
    (∀ s, ‖h s‖ ≤ 1) → ∀ t ≤ T, A p h t ∈ d.X
  window : ∀ (p : ℕ → ℝ) (h : ℕ → E), (∀ s, 0 ≤ p s) → (∀ s, p s ≤ (T:ℝ)+1) →
    (∀ s, ‖h s‖ ≤ 1) → ∀ a b, a ≤ b → b ≤ T → ∀ u ∈ d.X, ∀ M : ℝ, 0 ≤ M →
    (∀ t ∈ Ico a b, p (t+1) ≤ M) →
    (∑ t ∈ Ico a b, (⟪h t,A p h t-u⟫ + p (t+1)*dist (A p h t) (A p h (t+1)))) ≤
      C*(L*(1+M)+Real.sqrt (L*(∑ t ∈ Ico a b, (‖h t‖^2+p (t+1)*‖h t‖)))+1)

def played (T : ℕ) (A : Policy E) : Policy E := fun p h ↦
  SharpVectorNotice.held ((T:ℝ)+1) p (A (capped p T) (feedback p h T))

theorem played_notice {d : SharpLearner.Domain E} {T : ℕ} {L C : ℝ} {A : Policy E}
    (out : Outgoing d T L C A) {p p' : ℕ → ℝ} {h h' : ℕ → E} {t : ℕ} (ht : t ≤ T)
    (hp : ∀ k ≤ t+1, p k = p' k) (hh : ∀ k < t, h k = h' k) :
    played T A p h t = played T A p' h' t := by
  apply held_agree _ t (fun s hs ↦ hp _ (by omega))
  intro s hs
  have price (k : ℕ) (hk : k ≤ t+1) : capped p T k = capped p' T k := by
    simp only [capped,hp k hk]
  apply out.notice _ _ _ _ _ (by omega) (fun k hk ↦ price k (by omega))
  intro r hr
  have hrT : r ≤ T := by omega
  simp only [feedback, if_pos hrT]
  rw [SharpNoticeQueue.gradient_causal (terminal p T) (terminal p' T) hrT
    (fun k hk ↦ price k (by omega)) (fun k hk ↦ hh k (by omega))]

theorem played_mem {d : SharpLearner.Domain E} {T : ℕ} {L C : ℝ} {A : Policy E}
    (out : Outgoing d T L C A) {p : ℕ → ℝ} (hp : ∀ s, 0 ≤ p s) {h : ℕ → E}
    (hh : ∀ s ≤ T, ‖h s‖ ≤ 1) {t : ℕ} (ht : t ≤ T) : played T A p h t ∈ d.X :=
  held_mem d.X _ _ _ (out.feasible _ _ (cap_nonnegative hp T) (cap_bounded _ _) (feedback_bound hp hh)) ht

theorem normalized {d : SharpLearner.Domain E} {T : ℕ} {L C : ℝ} {A : Policy E}
    (out : Outgoing d T L C A) (hC : 1 ≤ C) (hKL : (DelaySchedule.levelCount T:ℝ) ≤ L)
    (p : ℕ → ℝ) (h : ℕ → E) (f : ℕ → E → ℝ) (u : E) (hp : ∀ s, 0 ≤ p s)
    (hh : ∀ t ≤ T, ‖h t‖ ≤ 1) (hu : u ∈ d.X)
    (hs : ∀ t ≤ T, f t (played T A p h t)-f t u ≤ ⟪h t,played T A p h t-u⟫)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) :
    regret f p (played T A p h) u a b ≤ (96*C)*
      (L^2*(1+LocalMovement.localMax p a b)+L*Real.sqrt (variation p h a b)) := by
  let q := capped p T
  let v := feedback p h T
  let y := A q v
  have hy := out.feasible q v (cap_nonnegative hp T) (cap_bounded p T) (feedback_bound hp hh)
  have diam (x) (hx : x ∈ d.X) (w) (hw : w ∈ d.X) : dist x w ≤ 1 := by
    simpa only [dist_eq_norm] using d.diam x hx w hw
  have hL : 1 ≤ L := le_trans (by simp [DelaySchedule.levelCount]) hKL
  rw [show (96:ℝ)*C=8*(12*C) by ring]
  apply uncap d.X diam T p hp h y hy hh f u hu hL (by linarith : 1 ≤ 12*C) hs _ hab hb
  intro i j hij hj M hM hloc
  have Hs (s) (hh' : s ≤ j) : q s = min (p s) ((T:ℝ)+1) := if_pos (hh'.trans hj)
  have qm (s) (hs' : s ∈ Ioc i j) : q s ≤ M := (Hs s (mem_Ioc.mp hs').2).le.trans (hloc _ hs')
  have hm (k) (hk : k ∈ Ico i j) : q (k+1) ≤ M := qm _ (mem_Ioc.mpr (by
    have := mem_Ico.mp hk; omega))
  have arg := out.window q v (cap_nonnegative hp T) (cap_bounded p T) (feedback_bound hp hh)
    i j hij hj u hu M hM hm
  let raw := fun t ↦ ((DelaySchedule.levelCount T:ℝ)+1)⁻¹ •
    SharpNoticeQueue.gradient q h T (terminal p T) t
  have ve (k) (hk : k ∈ Ico i j) : v k = raw k := if_pos (by have := mem_Ico.mp hk; omega)
  have arg' : (∑ t ∈ Ico i j, (⟪raw t,y t-u⟫ + q (t+1)*dist (y t) (y (t+1)))) ≤
      C*(L*(1+M)+Real.sqrt (L*(∑ t ∈ Ico i j, (‖raw t‖^2+q (t+1)*‖raw t‖)))+1) := by
    convert arg using 1
    · exact sum_congr rfl fun k hk ↦ by rw [← ve k hk]
    · congr 5
      exact sum_congr rfl fun k hk ↦ by rw [← ve k hk]
  have hc := SharpNoticeEnergyCapped.capped_window (legal hp hh) (cap_nonnegative hp T) y u
    (fun k hk ↦ diam _ (hy k hk) u hu) hij hj hM qm hC hKL arg'
  have eqm : movement q y i j = movement (fun s ↦ min (p s) ((T:ℝ)+1)) y i j := by
    apply sum_congr rfl; intro k hk; rw [Hs _ (by have := mem_Ico.mp hk; omega)]
  have eqv : variation q h i j = variation (fun s ↦ min (p s) ((T:ℝ)+1)) h i j := by
    apply sum_congr rfl; intro s hh'; rw [Hs _ (mem_Ioc.mp hh').2]
  rw [← eqm, ← eqv]
  exact hc

end
end CSC2421.SharpNoticePolicy
