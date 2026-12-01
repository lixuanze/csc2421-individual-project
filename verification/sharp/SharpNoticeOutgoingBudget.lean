import SharpNoticeBaseWeights
import SharpNoticeBaseTune

/-! Uniform numerical bounds used for every scored interval of the concrete bank. -/

namespace CSC2421.SharpNoticeBaseTune

open Finset SharpNoticeBase

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single horizon-wide bound for new accounts on each edge. -/
def charge (T : ℕ) : ℝ :=
  2 * ((T:ℝ)+1) * (Fintype.card (Index T (grid T)) : ℝ) * seedBirth T /
    rate (none : Index T (grid T))

theorem charge_nonneg (T : ℕ) : 0 ≤ charge T := by
  unfold charge
  have := seedBirth_pos T
  have := rate_pos (none : Index T (grid T))
  positivity

theorem fee_le_charge {T : ℕ} {P : ℝ} (hcap : P ≤ (T:ℝ)+1) :
    P * (Fintype.card (Index T (grid T)) : ℝ) * seedBirth T /
      rate (none : Index T (grid T)) ≤ charge T := by
  unfold charge
  apply div_le_div_of_nonneg_right _ (rate_pos _).le
  apply mul_le_mul_of_nonneg_right _ (seedBirth_pos T).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) T]

theorem window_births {T a b : ℕ} (hb : b ≤ T) :
    (∑ _t ∈ Ico a b, charge T) ≤ 1 := by
  rw [sum_const, nsmul_eq_mul]
  have hc : ((Ico a b).card : ℝ) ≤ (T:ℝ)+2 := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : b-a ≤ T+2)
  have bound := birth_movement T
  let c := (Fintype.card (Index T (grid T)):ℝ) * seedBirth T /
    rate (none : Index T (grid T))
  have hcp : 0 ≤ c := div_nonneg (mul_nonneg (by positivity) (seedBirth_pos T).le) (rate_pos _).le
  have heq : charge T = 2*((T:ℝ)+1)*c := by unfold charge c; ring
  have heq' : 2 * (2*((T:ℝ)+1)) * (Fintype.card (Index T (grid T)) : ℝ) * seedBirth T *
      ((T:ℝ)+2) / rate (none : Index T (grid T)) = ((T:ℝ)+2) * (4*((T:ℝ)+1)*c) := by
    unfold c; ring
  rw [heq'] at bound
  refine (mul_le_mul_of_nonneg_right hc (charge_nonneg T)).trans ?_
  rw [heq]
  apply le_trans _ bound
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) T]

theorem weight_sum_two (d : Domain E) {T t : ℕ} (p : ℕ → ℝ) (h : ℕ → E)
    (hp : ∀ s, 0 ≤ p s) (hcap : ∀ s, p s ≤ (T:ℝ)+1) (hg : ∀ s, ‖h s‖ ≤ 1)
    (ht : t ≤ T) :
    (∑ i, @weights _ _ _ d T (grid T) (seedBirth T) p h t i) ≤ 2 := by
  have htot := (weight_total d (seedBirth_pos T).le p h (fun t ↦ hp (t+1)) (fun s _ ↦ hg s)
    (fun t ↦ seed_eligible T p t (hcap _)) t ht).2
  have ht' : ((t+1:ℕ):ℝ) ≤ (T:ℝ)+2 := by exact_mod_cast (by omega : t+1 ≤ T+2)
  have hq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (Fintype.card (Index T (grid T)))))
    (seedBirth_pos T).le
  linarith only [htot,hq,birth_mass T]

end
end CSC2421.SharpNoticeBaseTune
