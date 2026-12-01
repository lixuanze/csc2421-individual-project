import SharpNoticeEnergy
import SharpNoticeBase
import OutgoingTuning

/-! A finite fee-independent rate grid for the projected accounts. The number of rates and
the logarithm of the reciprocal birth weight are logarithmic in the number of physical rounds. -/

namespace CSC2421.SharpNoticeBaseTune

open Finset SharpNoticeBase

noncomputable section

def grid (T : ℕ) := 2 * DelaySchedule.height T

def seedBirth (T : ℕ) := 1 / (2 : ℝ) ^ (20 + 10 * DelaySchedule.height T)

def budget (T : ℕ) : ℝ := 50 * (DelaySchedule.height T : ℝ)

theorem seedBirth_pos (T : ℕ) : 0 < seedBirth T := by unfold seedBirth; positivity

private theorem horizon {T : ℕ} : (T:ℝ) + 3 ≤ (2:ℝ)^(DelaySchedule.height T) := by
  have hn : T+3 < 2^(DelaySchedule.height T) :=
    (Nat.log2_lt (by omega : T+3 ≠ 0)).mp (by simp [DelaySchedule.height])
  exact_mod_cast hn.le

private theorem height_le {T : ℕ} :
    (DelaySchedule.height T : ℝ) ≤ (2:ℝ)^(DelaySchedule.height T) := by
  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := DelaySchedule.height T))

private theorem hpos (T : ℕ) : (1:ℝ) ≤ (DelaySchedule.height T : ℝ) := by
  unfold DelaySchedule.height
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ((T+3).log2)]

theorem budget_one (T : ℕ) : 1 ≤ budget T := by
  unfold budget
  linarith [hpos T]

theorem budget_levels (T : ℕ) : (DelaySchedule.levelCount T : ℝ) ≤ budget T := by
  simp only [DelaySchedule.levelCount, budget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  linarith [hpos T]

theorem budget_log (T : ℕ) :
    budget T ≤ (150 / Real.log 2) * Real.log (2*((T:ℝ)+1)) := by
  unfold budget
  have h := SharpNoticeEnergy.height_log T
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

theorem birth_log (T : ℕ) : Real.log (2 / seedBirth T) + 1 ≤ budget T := by
  unfold seedBirth budget
  rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h₂' : Real.log 2 ≤ 1 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂' (by positivity : (0:ℝ) ≤ 20+10*(DelaySchedule.height T : ℝ))
  linarith [hpos T]

theorem birth_log_one (T : ℕ) : 1 ≤ Real.log (2 / seedBirth T) := by
  unfold seedBirth
  rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at hl
  have hlev := hpos T
  nlinarith [mul_nonneg (sub_nonneg.mpr hlev) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

private theorem params (T : ℕ) :
    let R := (2:ℝ)^(DelaySchedule.height T)
    let N : ℝ := Fintype.card (Index T (grid T))
    N ≤ 4*R^2 ∧
    rate (none : Index T (grid T)) = 1/(4096*R^2) ∧
    seedBirth T = 1/(1048576*R^10) := by
  intro R N
  have hH : (DelaySchedule.height T : ℝ) ≤ R := height_le
  have hT : (T:ℝ)+3 ≤ R := horizon
  have hr : 1 ≤ R := one_le_pow₀ (by norm_num)
  constructor
  · dsimp only [N]
    simp only [Index, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, grid, Nat.cast_ofNat]
    have hn : (↑T+1:ℝ)*(2*(DelaySchedule.height T : ℝ)+1) ≤ R*(3*R) := by
      gcongr <;> linarith
    nlinarith [sq_nonneg (R-1)]
  constructor
  · simp only [rate, grid, mul_comm 2 (DelaySchedule.height T), pow_mul]
    dsimp [R]; ring
  · simp only [seedBirth, pow_add, mul_comm 10 (DelaySchedule.height T), pow_mul]
    dsimp [R]; norm_num

/-- The total raw mass introduced over all rounds is at most one. -/
theorem birth_mass (T : ℕ) :
    ((T:ℝ)+2) * (Fintype.card (Index T (grid T)) : ℝ) * seedBirth T ≤ 1 := by
  let R := (2:ℝ)^(DelaySchedule.height T)
  obtain ⟨hc,_,hβ⟩ := params T
  change (Fintype.card (Index T (grid T)) : ℝ) ≤ 4*R^2 at hc
  change seedBirth T = 1/(1048576*R^10) at hβ
  have hT : (T:ℝ)+3 ≤ R := horizon
  have hr : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hp : 0 < R := by linarith
  rw [hβ, ← div_eq_mul_one_div, div_le_one (by positivity)]
  have hm : ((T:ℝ)+2) * (Fintype.card (Index T (grid T)) : ℝ) ≤ R*(4*R^2) := by
    gcongr
    linarith
  have hpow : R^3 ≤ R^10 := pow_le_pow_right₀ hr (by decide)
  nlinarith only [hm,hpow,show 0 ≤ R^10 by positivity]

/-- Even at twice the normalized horizon, the sum of the movement allowances for new accounts
across all rounds is at most one. -/
theorem birth_movement (T : ℕ) :
    2 * (2*((T:ℝ)+1)) * (Fintype.card (Index T (grid T)) : ℝ) * seedBirth T *
      ((T:ℝ)+2) / rate (none : Index T (grid T)) ≤ 1 := by
  let R := (2:ℝ)^(DelaySchedule.height T)
  obtain ⟨hc,hη,hβ⟩ := params T
  change (Fintype.card (Index T (grid T)) : ℝ) ≤ 4*R^2 at hc
  change seedBirth T = 1/(1048576*R^10) at hβ
  change rate (none : Index T (grid T)) = 1/(4096*R^2) at hη
  have hT : (T:ℝ)+3 ≤ R := horizon
  have hr : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hp : 0 < R := by linarith
  have hm : 2 * (2*((T:ℝ)+1)) * (Fintype.card (Index T (grid T)) : ℝ) * ((T:ℝ)+2) ≤
      2*(2*R)*(4*R^2)*R := by gcongr <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4096*R^2)
  calc
    _ = (2*(2*((T:ℝ)+1))*(Fintype.card (Index T (grid T)):ℝ)*((T:ℝ)+2)*
        (4096*R^2)) / (1048576*R^10) := by rw [hβ,hη, div_div_eq_mul_div, div_one]; ring
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hpow : R^6 ≤ R^10 := pow_le_pow_right₀ hr (by decide)
      nlinarith only [hmul,hpow,show 0 ≤ R^10 by positivity]

theorem seed_eligible (T : ℕ) (p : ℕ → ℝ) (t : ℕ) (ht : p (t+1) ≤ (T:ℝ)+1) :
    eligible p (none : Index T (grid T)) t := by
  obtain ⟨_,hη,_⟩ := params T
  let R := (2:ℝ)^(DelaySchedule.height T)
  have hT : (T:ℝ)+3 ≤ R := horizon
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  unfold eligible
  rw [hη, div_mul_eq_mul_div, one_mul]
  change (1+p (t+1))/(4096*R^2) ≤ _
  rw [div_le_iff₀ (by positivity : 0 < 4096*R^2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR) (by linarith : 0 ≤ R)]

variable {E : Type*} [NormedAddCommGroup E]

/-- Choose the account born at `a` solely for analysis, after the trajectory is fixed.
For a local bound `M` larger than the global cap, tune against the smaller of the two. -/
theorem eligible_comparator (p : ℕ → ℝ) (g : ℕ → E) {T a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ T) (hg : ∀ t ≤ T, ‖g t‖ ≤ 1)
    (hpos : ∀ t, 0 ≤ p t) (hcap : ∀ t ≤ T, p t ≤ (T:ℝ)+1)
    {M : ℝ} (hM : 0 ≤ M) (hloc : ∀ s ∈ Ioc a b, p s ≤ M) :
    let L := budget T
    let V := ∑ t ∈ Ico a b, (‖g t‖^2 + p (t+1)*‖g t‖)
    ∃ j : Fin (grid T+1),
      let i : Index T (grid T) := some (⟨a,by omega⟩,j)
      (∀ t ∈ Ico a b, eligible p i t) ∧
      2*Real.log (2/seedBirth T) / rate i + 73*rate i*V + 72*min M ((T:ℝ)+1) + 1 ≤
        16600*(L*(1+M) + Real.sqrt (L*V)+1) := by
  intro L V
  let R := (2:ℝ)^(DelaySchedule.height T)
  let m := min M ((T:ℝ)+1)
  have hm : 0 ≤ m := le_min hM (by positivity)
  have ht : (T:ℝ)+3 ≤ R := horizon
  have hT : 0 ≤ (T:ℝ) := by positivity
  have hL : 1 ≤ L := budget_one T
  have hLp : 0 < L := by linarith
  have hv : 0 ≤ V := sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _)
    (mul_nonneg (hpos _) (norm_nonneg _))
  have hsum : V ≤ ∑ _t ∈ Ico a b, ((T:ℝ)+2) := by
    apply sum_le_sum
    intro t ht
    have ht' : t+1 ≤ T := by have := (mem_Ico.mp ht).2; omega
    have h₁ := hg t (by omega)
    have h₂ := mul_le_mul (hcap (t+1) ht') h₁ (norm_nonneg _) (by positivity)
    nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h₁) (by positivity : 0 ≤ 1+‖g t‖)]
  have hc : ((Ico a b).card : ℝ) ≤ (T:ℝ)+1 := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : b-a ≤ T+1)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hv' : V ≤ ((T:ℝ)+2)^2 := by
    nlinarith only [hsum,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (T:ℝ)+2),hT]
  have hs : Real.sqrt (L*V)/L ≤ (T:ℝ)+2 := by
    rw [div_le_iff₀ hLp]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hLp.le hv)]
    have hl2 : L ≤ L^2 := by nlinarith [mul_nonneg hLp.le (sub_nonneg.mpr hL)]
    nlinarith only [mul_le_mul_of_nonneg_left hv' hLp.le,
      mul_le_mul_of_nonneg_right hl2 (sq_nonneg ((T:ℝ)+2))]
  have hspan : 1 + m + Real.sqrt (L*V)/L ≤ 1*(2:ℝ)^grid T := by
    rw [one_mul]
    change _ ≤ (2:ℝ)^(2*DelaySchedule.height T)
    rw [Nat.mul_comm 2, pow_mul]
    change _ ≤ R^2
    have hi : m ≤ (T:ℝ)+1 := min_le_right _ _
    nlinarith only [sq_nonneg (R-1),ht,hs,hi]
  obtain ⟨j,hj,hr,hel,hcost⟩ :=
    MovementRegret.OutgoingTuning.eligible_grid_rate (grid T) hL (le_refl 1) hm hv hspan
  let i : Index T (grid T) := some (⟨a,by omega⟩,⟨j,by omega⟩)
  simp only [div_one] at hr hel hcost
  change 0 < rate i at hr
  change rate i*(1+m) ≤ _ at hel
  change L/rate i + 72*rate i*V + 72*m + 1 ≤ _ at hcost
  refine ⟨⟨j,by omega⟩,?_,?_⟩
  · intro t ht
    have h₁ : t+1 ∈ Ioc a b := by have := mem_Ico.mp ht; exact mem_Ioc.mpr ⟨by omega,by omega⟩
    have h₂ : p (t+1) ≤ m := le_min (hloc _ h₁) (hcap _ ((mem_Ioc.mp h₁).2.trans hb))
    exact (mul_le_mul_of_nonneg_left (add_le_add_left h₂ _) hr.le).trans hel
  · change 2*Real.log (2/seedBirth T)/rate i + 73*rate i*V + 72*m+1 ≤ _
    have hlog : Real.log (2/seedBirth T) ≤ L := by have := birth_log T; dsimp [L]; linarith
    have hld := div_le_div_of_nonneg_right hlog hr.le
    have hnew := mul_le_mul_of_nonneg_left (min_le_left M ((T:ℝ)+1)) hLp.le
    change L*m ≤ L*M at hnew
    rw [mul_div_assoc]
    nlinarith only [hcost,hld,hnew,hm,mul_nonneg hr.le hv]

end
end CSC2421.SharpNoticeBaseTune
