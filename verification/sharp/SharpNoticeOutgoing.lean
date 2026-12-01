import SharpNoticePolicy
import SharpNoticeOutgoingBudget
import SharpNoticeBaseCompare
import SharpNoticeMotionPaid

/-! The normalized outgoing estimate used in the proof of the vector fee-notice corollary.
The decisions, rates, weights, births, projected comparison points, and transfers are fixed
before the comparison window and comparator are chosen. -/

namespace CSC2421.SharpNoticeOutgoing

open Finset SharpNoticeBase SharpNoticeBaseTune
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Concrete outgoing learner at the announced fee, using no current or future loss feedback. -/
noncomputable def algorithm (d : Domain E) (T : ℕ) : SharpNoticeUnits.Policy E :=
  decision d T (grid T) (seedBirth T)

/-- With this normalized outgoing learner, all windows satisfy the exact premise used in
the vector queue reduction. -/
theorem outgoing (d : Domain E) (T : ℕ) :
    SharpNoticePolicy.Outgoing d T (budget T) 16600 (algorithm d T) where
  notice p p' h h' t _ hprice hpast :=
    decision_notice d T (grid T) (seedBirth T) t hprice hpast
  feasible p h hp hcap hg t ht :=
    decision_mem d (seedBirth_pos T).le p h (fun s ↦ hp _) (fun s _ ↦ hg s)
      (fun s ↦ seed_eligible T p s (hcap _)) t ht
  window := by
    intro p h hp hcap hg a b hab hb u hu M hM hloc
    rcases hab.eq_or_lt with rfl | hab
    · simp only [Ico_self, sum_empty, mul_zero, Real.sqrt_zero, add_zero]
      have hL := budget_one T
      positivity
    have hloc' : ∀ s ∈ Ioc a b, p s ≤ M := by
      intro s hs
      have h₁ := mem_Ioc.mp hs
      have h₂ : s - 1 ∈ Ico a b := mem_Ico.mpr ⟨by omega,by omega⟩
      simpa only [show s-1+1 = s by omega] using hloc _ h₂
    obtain ⟨j,hel,htune⟩ := eligible_comparator p h hab.le hb (fun t _ ↦ hg t) hp
      (fun s _ ↦ hcap s) hM hloc'
    let m := min M ((T:ℝ)+1)
    have hlocm (t : ℕ) (ht : t ∈ Ico a b) : p (t+1) ≤ m := le_min (hloc _ ht) (hcap _)
    have hseed (t : ℕ) := seed_eligible T p t (hcap _)
    have htotal (t : ℕ) (ht : t ≤ T) := weight_sum_two d p h hp hcap hg ht
    have hmovement (t : ℕ) (ht : t ∈ Ico a b) :
        p (t+1)*dist (algorithm d T p h t) (algorithm d T p h (t+1)) ≤
          average (@weights _ _ _ d T (grid T) (seedBirth T) p h t) p h t / 4 + charge T := by
      have htT : t < T := (mem_Ico.mp ht).2.trans_le hb
      exact (SharpNoticeMotion.one_step_movement d (seedBirth_pos T).le p h
        (fun s ↦ hp _) (fun s _ ↦ hg s) hseed t htT).trans (add_le_add_left (fee_le_charge (hcap _)) _)
    refine le_trans ?_ htune
    exact interval_regret d (seedBirth_pos T) (birth_log_one T) p h (fun s ↦ hp _)
      (fun s _ ↦ hg s) hseed htotal hab hb j (by omega) hel u hu m (le_min hM (by positivity))
      hlocm (fun _ ↦ charge T) (window_births hb) hmovement

end CSC2421.SharpNoticeOutgoing
