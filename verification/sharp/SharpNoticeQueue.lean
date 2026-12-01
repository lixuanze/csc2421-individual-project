import DelaySchedule
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The vector queue uses each source's norm to determine its first affordable release edge.
The delivered vector after round `t` uses fees only through edge `t+1`. -/

namespace CSC2421.SharpNoticeQueue

open Finset CSC2421.DelayedMovement CSC2421.DelaySchedule

variable {E : Type*} [NormedAddCommGroup E]

/-- Sum of the vectors released on the edge immediately after round `t`. -/
noncomputable def gradient (p : ℕ → ℝ) (h : ℕ → E) (T : ℕ) (hz : p (T+1) = 0)
    (t : ℕ) : E :=
  ∑ s ∈ batch (release p (fun s ↦ ‖h s‖) T hz) t, h s

/-- Each source threshold is the least integer power of two covering its entry price, observed
norm, and inverse-square floor. The stated formula uses the number of physical rounds `T+1`. -/
theorem threshold_spec (p : ℕ → ℝ) (h : ℕ → E) (T s : ℕ) (hp : 0 ≤ p s) :
    ∃ j : ℤ, threshold p (fun i ↦ ‖h i‖) T s = (2:ℝ)^j ∧
      p s + ‖h s‖ + 1/((T:ℝ)+1)^2 ≤ (2:ℝ)^j ∧
      ∀ k : ℤ, p s + ‖h s‖ + 1/((T:ℝ)+1)^2 ≤ (2:ℝ)^k → j ≤ k := by
  simpa only [abs_norm] using least_dyadic p (fun i ↦ ‖h i‖) T s hp

/-- The release rule bounds the waiting queue and both sets of sources crossing a window
boundary. This includes sources whose release is the terminal edge. -/
theorem queue_sizes {p : ℕ → ℝ} {h : ℕ → E} {T a b : ℕ}
    (input : BoundedInput p (fun s ↦ ‖h s‖) T) (hab : a ≤ b) (hb : b ≤ T) :
    let r := release p (fun s ↦ ‖h s‖) T input.terminal
    (pending r b).card ≤ levelCount T ∧ (batch r b).card ≤ levelCount T ∧
      (importedSources r a b).card ≤ levelCount T ∧
      (postponedSources r a b).card ≤ levelCount T := by
  dsimp only
  exact ⟨concrete_pending_card_le input hb, concrete_batch_card_le input hb,
    (card_le_card (imported_subset_pending _ _ _)).trans (concrete_pending_card_le input (hab.trans hb)),
    (card_le_card (postponed_subset_pending _ _ _)).trans (concrete_pending_card_le input hb)⟩

/-- Equality of the observed vector and fee prefixes determines the released sum.
The mathematical definition of the first affordable edge permits this causal implementation. -/
theorem gradient_causal {p p' : ℕ → ℝ} {h h' : ℕ → E} {T t : ℕ}
    (hz : p (T+1) = 0) (hz' : p' (T+1) = 0) (ht : t ≤ T)
    (hp : ∀ i ≤ t+1, p i = p' i) (hh : ∀ s ≤ t, h s = h' s) :
    gradient p h T hz t = gradient p' h' T hz' t := by
  classical
  let r := release p (fun s ↦ ‖h s‖) T hz
  let r' := release p' (fun s ↦ ‖h' s‖) T hz'
  have rel (s : ℕ) (hs : s ≤ t) : r s = t+1 ↔ r' s = t+1 := by
    have hq : threshold p (fun s ↦ ‖h s‖) T s = threshold p' (fun s ↦ ‖h' s‖) T s := by
      simp only [threshold, scaledTarget, hp _ (by omega : s ≤ t+1), hh _ hs]
    dsimp only [r,r']
    rw [release_eq_iff _ _ _ _ (hs.trans ht), release_eq_iff _ _ _ _ (hs.trans ht),
      hq, hp _ le_rfl]
    constructor <;> rintro ⟨ha,hb,hw⟩ <;> refine ⟨ha,hb,fun i hsi hi ↦ ?_⟩
    · rw [← hp _ hi.le]; exact hw _ hsi hi
    · rw [hp _ hi.le]; exact hw _ hsi hi
  have eq : batch r t = batch r' t := by
    ext s
    simp only [batch, mem_filter, mem_range]
    constructor <;> rintro ⟨hs,he⟩
    · exact ⟨hs,(rel s (by omega)).mp he⟩
    · exact ⟨hs,(rel s (by omega)).mpr he⟩
  change ∑ s ∈ batch r t, h s = ∑ s ∈ batch r' t, h' s
  rw [← eq]
  apply sum_congr rfl
  intro s hs
  simp only [batch, mem_filter, mem_range] at hs
  exact hh s (by omega)

end CSC2421.SharpNoticeQueue
