import SharpNoticeConclusion
import SharpNoticeOutgoing
import SharpNoticeOracle

/-! Corollary G.1. A single one-fee-notice policy, its actual supporting-feedback trace,
and its original-unit regret on every interval against every fixed feasible action. -/
namespace CSC2421.SharpNoticeG1

open SharpNoticeConclusion SharpNoticeUncap SharpNoticeUnits
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Depends on the decision set, the subgradient bound, and the horizon; the interval,
comparator, and future prices are not parameters of the learner. -/
def learner (d : SharpRescale.RawDomain E) (G : ℝ) (T : ℕ) : Policy E :=
  original d G T (SharpNoticeOutgoing.algorithm (SharpRescale.normalized d) T)

theorem one_fee_notice (d : SharpRescale.RawDomain E) (G : ℝ) {T t : ℕ} (ht : t ≤ T)
    {p p' : ℕ → ℝ} {h h' : ℕ → E} (hp : ∀ s ≤ t+1, p s = p' s)
    (hh : ∀ s < t, h s = h' s) :
    learner d G T p h t = learner d G T p' h' t :=
  notice d G (SharpNoticeOutgoing.outgoing _ T) ht hp hh

/-- Deterministic pathwise statement. It also applies when legal gradients are selected
adaptively after observing the actions. Here T is the final index, so the horizon is T+1. -/
theorem interval_on_feedback (d : SharpRescale.RawDomain E) {G : ℝ} (hG : 0 < G) (T : ℕ)
    (p : ℕ → ℝ) (hp : ∀ s, 0 ≤ p s) (h : ℕ → E) (hh : ∀ t ≤ T, ‖h t‖ ≤ G)
    (f : ℕ → E → ℝ) (hs : ∀ t ≤ T, ∀ u ∈ d.X, f t (learner d G T p h t)-f t u ≤
      ⟪h t,learner d G T p h t-u⟫) :
    let l := Real.log (2*((T:ℝ)+1))
    ∀ a b, a ≤ b → b ≤ T → ∀ u ∈ d.X, regret f p (learner d G T p h) u a b ≤
      coefficient 16600*d.diameter*((G+LocalMovement.localMax p a b)*l^2+
        Real.sqrt (variation p h a b)*l) := by
  intro l a b hab hb u hu
  exact interval d hG (by norm_num : (1:ℝ) ≤ 16600) (SharpNoticeOutgoing.outgoing _ T)
    p hp h hh f u hu (fun t ht ↦ hs t ht u hu) hab hb

/-- Full vector fee-notice corollary. The learner queries a bounded supporting oracle
at its played action on each round. All windows and comparators use that same trace. -/
theorem price_notice (d : SharpRescale.RawDomain E) {G : ℝ} (hG : 0 < G) (T : ℕ)
    (p : ℕ → ℝ) (hp : ∀ s, 0 ≤ p s) (f : ℕ → E → ℝ) (reply : ℕ → E → E)
    (bounded : ∀ t ≤ T, ∀ x ∈ d.X, ‖reply t x‖ ≤ G)
    (support : ∀ t ≤ T, ∀ x ∈ d.X, ∀ u ∈ d.X, f t x-f t u ≤ ⟪reply t x,x-u⟫) :
    let A := learner d G T
    let h := SharpNoticeOracle.trace A p d.X T reply
    let x := A p h
    let l := Real.log (2*((T:ℝ)+1))
    (∀ t ≤ T, x t ∈ d.X ∧ h t = reply t (x t) ∧ ‖h t‖ ≤ G) ∧
    ∀ a b, a ≤ b → b ≤ T → ∀ u ∈ d.X, regret f p x u a b ≤
      coefficient 16600*d.diameter*((G+LocalMovement.localMax p a b)*l^2+
        Real.sqrt (variation p h a b)*l) := by
  intro A h x l
  have run := SharpNoticeOracle.realization A p d.X T G hG.le reply bounded
    (fun _ _ t ht hh ↦ one_fee_notice d G ht (fun _ _ ↦ rfl) hh)
    (fun v hv t ht ↦ feasible d hG (SharpNoticeOutgoing.outgoing _ T) hp hv ht)
  refine ⟨run, interval_on_feedback d hG T p hp h (fun t ht ↦ (run t ht).2.2) f ?_⟩
  intro t ht u hu
  change f t (x t)-f t u ≤ ⟪h t,x t-u⟫
  have he : h t = reply t (x t) := (run t ht).2.1
  rw [he]
  exact support t ht _ (run t ht).1 _ hu

end
end CSC2421.SharpNoticeG1
