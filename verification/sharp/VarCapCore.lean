import VarCapCompare
import VarCapMotion
import VarCapInterval

/-! Combining the actual mixture movement, account comparison, and data-dependent rate. -/

namespace CSC2421.VarCapCore

open Finset VarCapBase SharpNoticeBaseTune
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This bound uses a single horizon-sized grid even if there are fewer auxiliary rounds. -/
theorem window (d : Domain E) {N T : ℕ} (hNT : N ≤ T) (p : Schedule) (g : ℕ → E)
    (hH : ∀ t, 1 ≤ p.cap t ∧ p.cap t ≤ T)
    (hp : ∀ t, 0 ≤ p (t+1) ∧ p (t+1) ≤ 2*T) (hg : ∀ t, ‖g t‖ ≤ p.cap t)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) (u : E) (hu : u ∈ d.X)
    {A : ℝ} (hA : 1 ≤ A) (hAmax : A ≤ 3*T) (hloc : ∀ t ∈ Ico a b, p.cap t + p (t+1) ≤ A) :
    let x := decision d N (grid T) (seedBirth T) p g
    let V := ∑ t ∈ Ico a b, (‖g t‖^2 + p (t+1)*‖g t‖)
    (∑ t ∈ Ico a b, (⟪g t,x t-u⟫ + p (t+1)*dist (x t) (x (t+1)))) ≤
      17000 * (budget T*A + Real.sqrt (budget T*V) + 1) := by
  intro x V
  have hseed (t : ℕ) : eligible p (none : Index N (grid T)) t :=
    VarCapTune.seed_gate (hH t).2 (hp t).2
  have hcard := VarCapInterval.card_mono (n := grid T) hNT
  have total (t : ℕ) (ht : t ≤ N) :
      (∑ i, @weights _ _ _ d N (grid T) (seedBirth T) p g t i) ≤ 2 := by
    have hw := (weight_total d (seedBirth_pos T).le p g (fun k ↦ (hp k).1)
      (fun k _ ↦ hg k) hseed t ht).2
    have hround : ((t+1:ℕ):ℝ) ≤ (T:ℝ)+2 := by exact_mod_cast (by omega : t+1 ≤ T+2)
    have hbound := mul_le_mul hround hcard (by positivity) (by positivity)
    linarith only [hw, mul_le_mul_of_nonneg_right hbound (seedBirth_pos T).le, birth_mass T]
  obtain ⟨j, hrate, hcost⟩ := VarCapTune.eligible_comparator p.cap p g hab (hb.trans hNT)
    (fun t _ ↦ hg t) (fun t _ ↦ (hH t).2) (fun t _ ↦ (hp t).1) (fun t _ ↦ (hp t).2)
    hA hAmax hloc
  have move (t : ℕ) (ht : t ∈ Ico a b) :
      p (t+1)*dist (x t) (x (t+1)) ≤
        average (@weights _ _ _ d N (grid T) (seedBirth T) p g t) p g t / 4 + charge T := by
    apply (VarCapMotion.one_step_movement d (seedBirth_pos T).le p g (fun k ↦ (hp k).1)
      (fun k _ ↦ hg k) hseed t ((mem_Ico.mp ht).2.trans_le hb)).trans
    apply add_le_add_left
    refine le_trans ?_ (VarCapTune.fee_le_charge (hp t).2)
    apply div_le_div_of_nonneg_right _ (rate_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (hp t).1) (seedBirth_pos T).le
  exact (interval_regret d (seedBirth_pos T) (birth_log_one T) p g (fun k ↦ (hp k).1)
    (fun k _ ↦ hg k) hseed total hab hb j (by omega) hrate u hu A (by linarith only [hA])
    (fun k hk ↦ by linarith only [hloc k hk,(hH k).1]) (fun _ ↦ charge T)
    (window_births (hb.trans hNT)) move).trans hcost

end
end CSC2421.VarCapCore
