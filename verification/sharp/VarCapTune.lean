import SharpNoticeOutgoingBudget

/-! Rate choice for the projected learner with varying announced caps (Lemma B.1).
The grid is shared by all intervals. Its depth depends only on the horizon. -/

namespace CSC2421.VarCapTune

open Finset SharpNoticeBase SharpNoticeBaseTune

noncomputable section

private theorem grid_span (T : ℕ) : ((T : ℝ) + 3)^2 ≤ (2 : ℝ)^(grid T) := by
  have hN : T + 3 < 2^(DelaySchedule.height T) :=
    (Nat.log2_lt (by omega : T + 3 ≠ 0)).mp (by simp [DelaySchedule.height])
  have hR : (T : ℝ) + 3 ≤ (2 : ℝ)^(DelaySchedule.height T) := by exact_mod_cast hN.le
  rw [grid, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hR 2

/-- The seed rate remains eligible even when a cap and a fee reach their horizon-wide maxima. -/
theorem seed_gate {T : ℕ} {h p : ℝ} (hh : h ≤ T) (hp : p ≤ 2*T) :
    rate (none : Index T (grid T)) * (h + p) ≤ 1/4096 := by
  have hs := grid_span T
  have hT : 0 ≤ (T : ℝ) := by positivity
  have hspan : h + p ≤ (2 : ℝ)^grid T := by nlinarith only [hh,hp,hs,hT,sq_nonneg (T:ℝ)]
  change ((1 / 4096 : ℝ) / (2 : ℝ)^grid T)*(h+p) ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ)<2^grid T)]
  linarith

/-- The birth allowance already has room for outgoing prices up to twice the horizon. -/
theorem fee_le_charge {T : ℕ} {p : ℝ} (hp : p ≤ 2 * T) :
    p * (Fintype.card (Index T (grid T)) : ℝ) * seedBirth T /
      rate (none : Index T (grid T)) ≤ charge T := by
  unfold charge
  apply div_le_div_of_nonneg_right _ (rate_pos _).le
  apply mul_le_mul_of_nonneg_right _ (seedBirth_pos T).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

variable {E : Type*} [NormedAddCommGroup E]

/-- Every nonempty interval admits a comparison account born at its first round. Its rate
is eligible throughout the interval, and the comparison cost depends only on the local
maximum of the sum of the cap and price, and the energy of the observed gradients. -/
theorem eligible_comparator (H p : ℕ → ℝ) (g : ℕ → E) {T a b : ℕ}
    (hab : a < b) (hb : b ≤ T)
    (hg : ∀ t ∈ Ico a b, ‖g t‖ ≤ H t) (hH : ∀ t ∈ Ico a b, H t ≤ (T:ℝ))
    (hp : ∀ t ∈ Ico a b, 0 ≤ p (t+1)) (hP : ∀ t ∈ Ico a b, p (t+1) ≤ 2*T)
    {A : ℝ} (hA₁ : 1 ≤ A) (hA₃ : A ≤ 3*T)
    (hloc : ∀ t ∈ Ico a b, H t + p (t+1) ≤ A) :
    let L := budget T
    let V := ∑ t ∈ Ico a b, (‖g t‖^2 + p (t+1)*‖g t‖)
    ∃ j : Fin (grid T+1),
      let i : Index T (grid T) := some (⟨a,by omega⟩,j)
      (∀ t ∈ Ico a b, rate i*(H t+p (t+1)) ≤ 1/4096) ∧
      2*Real.log (2/seedBirth T) / rate i + 73*rate i*V + 72*A + 1 ≤
        17000*(L*A + Real.sqrt (L*V)+1) := by
  intro L V
  have hT : 0 ≤ (T:ℝ) := by positivity
  have hL : 1 ≤ L := budget_one T
  have hLp : 0 < L := by linarith
  have hV : 0 ≤ V := sum_nonneg fun t ht ↦ add_nonneg (sq_nonneg _)
    (mul_nonneg (hp t ht) (norm_nonneg _))
  have hsum : V ≤ ∑ _t ∈ Ico a b, 3*(T:ℝ)^2 := by
    apply sum_le_sum
    intro t ht
    have hn := (hg t ht).trans (hH t ht)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hp' := mul_le_mul (hP t ht) hn (norm_nonneg _) (by positivity)
    nlinarith only [hsq,hp']
  rw [sum_const,nsmul_eq_mul] at hsum
  have hc : ((Ico a b).card : ℝ) ≤ (T:ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : b-a ≤ T)
  have hv : V ≤ ((T:ℝ)*((T:ℝ)+3))^2 := by
    have hbound := hsum.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    nlinarith only [hbound, show 0 ≤ (T:ℝ)^4 by positivity,
      show 0 ≤ (T:ℝ)^3 by positivity, sq_nonneg (T:ℝ)]
  have hs : Real.sqrt (L*V)/L ≤ (T:ℝ)*((T:ℝ)+3) := by
    rw [div_le_iff₀ hLp]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hLp.le hV), mul_pow]
    have hLsq : L ≤ L^2 := by nlinarith [mul_nonneg hLp.le (sub_nonneg.mpr hL)]
    calc
      L*V ≤ L*((T:ℝ)*((T:ℝ)+3))^2 := mul_le_mul_of_nonneg_left hv hLp.le
      _ ≤ _ := by simpa [mul_comm] using
                    mul_le_mul_of_nonneg_right hLsq (sq_nonneg ((T:ℝ)*((T:ℝ)+3)))
  have hspan : 1+(A-1)+Real.sqrt (L*V)/L ≤ 1*(2:ℝ)^grid T := by
    nlinarith only [hs,hA₃,grid_span T]
  obtain ⟨j,hj,hr,hel,cost⟩ := MovementRegret.OutgoingTuning.eligible_grid_rate
    (grid T) hL (le_refl 1) (sub_nonneg.mpr hA₁) hV hspan
  let i : Index T (grid T) := some (⟨a,by omega⟩,⟨j,by omega⟩)
  simp only [div_one,show 1+(A-1) = A by ring] at hr hel cost
  change 0 < rate i at hr
  change rate i*A ≤ _ at hel
  change L/rate i + 72*rate i*V + 72*(A-1)+1 ≤ _ at cost
  refine ⟨⟨j,by omega⟩,fun t ht ↦ (mul_le_mul_of_nonneg_left (hloc t ht) hr.le).trans hel,?_⟩
  change 2*Real.log (2/seedBirth T)/rate i + 73*rate i*V + 72*A + 1 ≤ _
  have hlog : Real.log (2/seedBirth T) ≤ L := by have := birth_log T; dsimp [L]; linarith
  have hld := div_le_div_of_nonneg_right hlog hr.le
  have hA : 0 ≤ A := by linarith
  rw [mul_div_assoc]
  nlinarith only [cost,hld,mul_nonneg hr.le hV,mul_nonneg hLp.le hA,Real.sqrt_nonneg (L*V),hA]

end
end CSC2421.VarCapTune
