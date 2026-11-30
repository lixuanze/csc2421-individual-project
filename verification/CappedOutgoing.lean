import ConcreteLocalMovement
import MovementBudgets

/-!
# Instantiating the outgoing-price guarantee with finite window accounts
-/

namespace MovementRegret.CappedOutgoing

open Finset LocalMovement OutgoingTuning OutgoingMovement WindowAccounts
open DelaySchedule MovementBudgets

noncomputable section

def prescribed (T : ℕ) (μ : ℕ → ℝ) : AccountSchedule (Account T (gridEnd T)) :=
  schedule T (gridEnd T) (levelCount T) (birthWeight T) μ

private def trim (T : ℕ) (g : ℕ → ℝ) (t : ℕ) : ℝ := if t ≤ T then g t else 0

def policy (T : ℕ) (μ : ℕ → ℝ) : Policy :=
  fun g t ↦ (prescribed T μ).prediction ((prescribed T μ).weight (trim T g) μ t)

private theorem span_from_energy {N L H M Λ V : ℝ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hH : 1 ≤ H) (hM : 0 ≤ M) (hMΛ : M ≤ Λ)
    (hVcap : V ≤ N * H * (H + Λ)) :
    H + M + Real.sqrt (L * V) / L ≤ (N + 2) * (H + Λ) := by
  let Q := N * (H + Λ)
  have hΛ : 0 ≤ Λ := hM.trans hMΛ
  have hL' : 0 < L := by linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hHH : H ≤ Q := by
    calc
      H ≤ H + Λ := by linarith
      _ = 1 * (H + Λ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)
  have hs : V ≤ Q ^ 2 := by
    rw [pow_two]
    apply hVcap.trans
    calc
      _ = H * Q := by dsimp [Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHH hQ
  have hN' : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL'.le (show 0 ≤ L - 1 by linarith)]
  have hsq : L * V ≤ (Q * L) ^ 2 := by
    rw [mul_pow, mul_comm (Q ^ 2)]
    exact (mul_le_mul_of_nonneg_left hs hL'.le).trans
      (mul_le_mul_of_nonneg_right hN' (sq_nonneg Q))
  have hr : Real.sqrt (L * V) ≤ Q * L :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hQ hL'.le, hsq⟩
  have hr' := (div_le_iff₀ hL').mpr hr
  dsimp [Q] at hr'
  nlinarith only [hr', hMΛ, show 0 ≤ H + Λ by positivity]

theorem seed_gate (T : ℕ) (μ : ℕ → ℝ)
    (hcap : ∀ t, μ (t + 1) ≤ auxiliaryCap T) (t : ℕ) :
    gridRate (levelCount T) (gridEnd T) * ((levelCount T : ℝ) + μ (t + 1)) ≤
      1 / 4096 := by
  let H : ℝ := levelCount T
  let P : ℝ := (2 : ℝ) ^ gridEnd T
  have hH : 0 < H := by
    change 0 < (levelCount T : ℝ)
    exact_mod_cast (levelCount_positive T)
  have hQ : 0 ≤ H + auxiliaryCap T := by unfold auxiliaryCap; positivity
  have hsize : H + μ (t + 1) ≤ H * P := by
    calc
      _ ≤ H + auxiliaryCap T := add_le_add_left (hcap t) _
      _ = 1 * (H + auxiliaryCap T) := by ring
      _ ≤ ((T : ℝ) + 3) * (H + auxiliaryCap T) :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) T]) hQ
      _ ≤ _ := enough_rates T
  have hp : 0 < P := by dsimp [P]; positivity
  change ((1 / 4096 : ℝ) / H / P) * (H + μ (t + 1)) ≤ _
  calc
    _ ≤ ((1 / 4096 : ℝ) / H / P) * (H * P) := by gcongr
    _ = _ := by field_simp [hH.ne', hp.ne']; ring

private theorem energy_le {T a b : ℕ} {g μ : ℕ → ℝ} {H Λ : ℝ} (hb : b ≤ T)
    (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hg : ∀ t, |g t| ≤ H)
    (hμ : ∀ t, μ (t + 1) ≤ Λ) :
    LocalMovement.outgoingEnergy μ g a b ≤ ((T : ℝ) + 1) * H * (H + Λ) := by
  have hc : (Ico a b).card ≤ T + 1 := by
    rw [← card_range (T + 1)]
    apply card_le_card
    intro t ht
    have ht' := (mem_Ico.mp ht).2
    exact mem_range.mpr (by omega)
  calc
    _ ≤ ∑ _t ∈ Ico a b, H * (H + Λ) := by
      apply sum_le_sum
      intro t _
      have hsq := (sq_le_sq₀ (abs_nonneg (g t)) hH).mpr (hg t)
      rw [sq_abs] at hsq
      have hm := mul_le_mul (hμ t) (hg t) (abs_nonneg (g t)) hΛ
      nlinarith only [hsq, hm]
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem cost_affine (price g x : ℕ → ℝ) (a b : ℕ) (u : ℝ) :
    LocalMovement.outgoingCost price g x a b u =
      ((∑ t ∈ Ico a b, g t * x t) +
        ∑ t ∈ Ico a b, price (t + 1) * |x (t + 1) - x t|) -
        (∑ t ∈ Ico a b, g t) * u := by
  simp only [LocalMovement.outgoingCost, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Finite interval accounts give the tuned outgoing bound once their concrete
one-step movement and birth charge have been discharged. -/
theorem outgoing_of_steps (T : ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ t, 0 ≤ μ (t + 1)) (hcap : ∀ t, μ (t + 1) ≤ auxiliaryCap T)
    (hmove : ∀ (g : ℕ → ℝ), (∀ t, |g t| ≤ (levelCount T : ℝ)) → ∀ t < T,
      μ (t + 1) * |(prescribed T μ).prediction ((prescribed T μ).weight g μ (t + 1)) -
        (prescribed T μ).prediction ((prescribed T μ).weight g μ t)| ≤
          (prescribed T μ).averagePenalty g μ t ((prescribed T μ).weight g μ t) / 4 +
            1 / ((T : ℝ) + 1)) :
    OutgoingGuarantee (policy T μ) μ T (levelCount T) (logBudget T) 8300 := by
  let H : ℝ := levelCount T
  let L := logBudget T
  let β := birthWeight T
  let n := gridEnd T
  let C := prescribed T μ
  have hH : 1 ≤ H := by
    change (1 : ℝ) ≤ (levelCount T : ℝ)
    exact_mod_cast levelCount_positive T
  have hH' : 0 < H := by linarith
  have hL : 1 ≤ L := hH.trans (level_le_logBudget T)
  have hβ : 0 < β := birthWeight_pos T
  have hΛ : 0 ≤ auxiliaryCap T := by unfold auxiliaryCap; positivity
  have P : Admissible C μ H (active T n H μ) (.inl false) :=
    admissible hH' hβ.le hμ (seed_gate T μ hcap)
  refine ⟨?_, ?_⟩
  · intro g g' t hagree
    change C.prediction (C.weight (trim T g) μ t) = C.prediction (C.weight (trim T g') μ t)
    apply congrArg C.prediction
    apply C.weight_depends_on_past t
    intro s hs
    by_cases hst : s ≤ T <;> simp [trim, hst, hagree s hs]
  · intro g hg
    let z := trim T g
    let x := fun t ↦ C.prediction (C.weight z μ t)
    have hz : ∀ t, |z t| ≤ H := by
      intro t
      by_cases ht : t ≤ T
      · simpa [z, trim, ht] using hg t ht
      · simpa [z, trim, ht] using hH'.le
    have hx (t : ℕ) : |x t| ≤ 1 := P.prediction_bound (P.weight_state z hz t)
    refine ⟨fun t _ ↦ hx t, ?_⟩
    intro a b hab hb M u hM hu hm
    let V := LocalMovement.outgoingEnergy μ z a b
    let M' := min M (auxiliaryCap T)
    have hM' : 0 ≤ M' := le_min hM hΛ
    have hM'le : M' ≤ auxiliaryCap T := min_le_right _ _
    have hM'M : M' ≤ M := min_le_left _ _
    have hml (t : ℕ) (ht : t ∈ Ico a b) : μ (t + 1) ≤ M' := le_min (hm t ht) (hcap t)
    have hV : 0 ≤ V := by
      apply sum_nonneg
      intro t _
      exact add_nonneg (sq_nonneg _) (mul_nonneg (hμ t) (abs_nonneg _))
    have hVcap := energy_le hb hH'.le hΛ hz hcap (a := a)
    have hspan := span_from_energy (N := (T : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) T])
      hL hH hM' hM'le hVcap
    have hspan' : H + M' + Real.sqrt (L * V) / L ≤ H * (2 : ℝ) ^ n :=
      hspan.trans (by convert enough_rates T using 1; ring)
    have hsRaw : ∀ side : Bool, LocalMovement.outgoingCost μ z x a b (WindowAccounts.sign side) ≤
        8300 * (L * (H + M') + Real.sqrt (L * V) + 1) := by
      intro side
      rcases hab.eq_or_lt with he | hlt
      · subst b
        simpa [LocalMovement.outgoingCost, LocalMovement.outgoingEnergy, V] using
          (show 0 ≤ (8300 : ℝ) * (L * (H + M') + 1) by positivity)
      obtain ⟨j, hj, hjpos, hjGate, htuned⟩ := eligible_grid_rate n hL hH hM' hV hspan'
      have hGate : ∀ t ∈ Icc a (b - 1), gridRate H j * (H + μ (t + 1)) ≤ 1 / 4096 := by
        intro t ht
        have hh := mem_Icc.mp ht
        exact (mul_le_mul_of_nonneg_left (add_le_add_left (hml t (mem_Ico.mpr (by omega))) H)
          hjpos.le).trans hjGate
      have ha : a ≤ T := hlt.le.trans hb
      have hb' : b - 1 ≤ T := (Nat.sub_le _ _).trans hb
      let i := comparatorAccount ha hb' hj side
      have hbirth_eq : C.birth a i = β := comparator_birth ha hb' hj side (by omega) hGate
      have hbirth : β ≤ C.birth a i := hbirth_eq.ge
      have htcap : (∑ j, C.initial j) + (∑ s ∈ range b, ∑ j, C.birth s j) ≤ 2 := by
        rw [show (∑ j, C.initial j) = 1 from total_initial]
        have hh := sum_le_sum (s := range b) (fun t _ ↦
          birth_mass_le (T := T) (n := n) (μ := μ) (H := H) hβ.le t)
        simp only [sum_const, card_range, nsmul_eq_mul] at hh
        have hbR : (b : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast (show b ≤ T + 1 by omega)
        have hhi := (mul_le_mul_of_nonneg_right hbR
          (show 0 ≤ (Fintype.card (Account T n) : ℝ) * β by positivity)).trans
            (by simpa only [mul_assoc] using (birth_budgets T).1)
        have hbirths : (∑ s ∈ range b, ∑ j, C.birth s j) ≤ 1 := hh.trans hhi
        linarith only [hbirths]
      have hcomp := P.schedule_interval_regret z (fun _ ↦ 1 / ((T : ℝ) + 1)) hz
        hlt hβ hM' hbirth htcap
        (fun t ht ↦ comparator_active ha hb' hj side (by omega) hGate
          (mem_Icc.mpr (by have := mem_Ico.mp ht; omega)))
        (fun t _ hs ↦ mt (comparator_retired_iff ha hb' hj side t).mp (by omega))
        hml (fun t ht ↦ hmove z hz t ((mem_Ico.mp ht).2.trans_le hb))
      have hsign : C.sign i = WindowAccounts.sign side := comparator_sign ha hb' hj side
      have hrate : C.rate i = gridRate H j := comparator_rate ha hb' hj side
      rw [hsign, hrate] at hcomp
      have hrough : LocalMovement.outgoingCost μ z x a b (WindowAccounts.sign side) ≤
          L / gridRate H j + 72 * gridRate H j * V + 72 * M' + 1 := by
        have hcard : (Ico a b).card ≤ T + 1 := by
          rw [← card_range (T + 1)]
          exact card_le_card fun t ht ↦ mem_range.mpr (by have := (mem_Ico.mp ht).2; omega)
        have hsum : (∑ _t ∈ Ico a b, 1 / ((T : ℝ) + 1)) ≤ 1 := by
          simp only [sum_const, nsmul_eq_mul]
          rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
          exact_mod_cast hcard
        have hlog : Real.log (2 / β) / gridRate H j ≤ L / gridRate H j :=
          div_le_div_of_nonneg_right (log_of_birthWeight_le T) hjpos.le
        have hcomp' : LocalMovement.outgoingCost μ z x a b (WindowAccounts.sign side) ≤
            Real.log (2 / β) / gridRate H j + 72 * gridRate H j * V +
              72 * M' + ∑ _t ∈ Ico a b, 1 / ((T : ℝ) + 1) := by
          simpa only [OutgoingMovement.outgoingRegret, Finset.sum_add_distrib, x, V,
            LocalMovement.outgoingCost, LocalMovement.outgoingEnergy,
            OutgoingMovement.outgoingEnergy] using hcomp
        exact hcomp'.trans (by linarith only [hlog, hsum])
      exact hrough.trans htuned
    have hzCost : LocalMovement.outgoingCost μ g x a b u =
        LocalMovement.outgoingCost μ z x a b u := by
      unfold LocalMovement.outgoingCost
      congr 1
      apply sum_congr rfl
      intro t ht
      simp [z, trim, ((mem_Ico.mp ht).2.le.trans hb)]
    have hzEnergy : LocalMovement.outgoingEnergy μ g a b = V := by
      change (∑ t ∈ Ico a b, _) = ∑ t ∈ Ico a b, _
      apply sum_congr rfl
      intro t ht
      simp [z, trim, ((mem_Ico.mp ht).2.le.trans hb)]
    change LocalMovement.outgoingCost μ g x a b u ≤ _
    rw [hzCost, hzEnergy]
    have hcentral := interpolate_signs (cost_affine μ z x a b) hu
      (by simpa [WindowAccounts.sign] using hsRaw false)
      (by simpa [WindowAccounts.sign] using hsRaw true)
    refine hcentral.trans ?_
    gcongr

/-- The fixed birth weight pays for its exact contribution to movement. -/
theorem outgoing_guarantee (T : ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ t, 0 ≤ μ (t + 1)) (hcap : ∀ t, μ (t + 1) ≤ auxiliaryCap T) :
    OutgoingGuarantee (policy T μ) μ T (levelCount T) (logBudget T) 8300 := by
  apply outgoing_of_steps T μ hμ hcap
  intro g hg t _
  let H : ℝ := levelCount T
  let n := gridEnd T
  let β := birthWeight T
  let C := prescribed T μ
  let N : ℝ := Fintype.card (Account T n)
  let budget : ℝ := 1 / ((T : ℝ) + 1)
  have hH : 0 < H := by
    change 0 < (levelCount T : ℝ)
    exact_mod_cast (levelCount_positive T)
  have hβ := (birthWeight_pos T).le
  have P : Admissible C μ H (active T n H μ) (.inl false) :=
    admissible hH hβ hμ (seed_gate T μ hcap)
  have hB : 2 * auxiliaryCap T * (2 : ℝ) ^ n * N * β ≤ budget :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)).mpr
      (by simpa only [one_mul] using (birth_budgets T).2)
  have hW : (∑ i, C.birth (t + 1) i * C.rate i) ≤ N * β * gridRate H 0 :=
    rate_weighted_birth_le hβ hH (t + 1)
  have hr : gridRate H 0 = gridRate H n * (2 : ℝ) ^ n := by
    rw [gridRate, gridRate, pow_zero, div_one, div_mul_cancel₀ _ (by positivity)]
  have hweighted : 2 * μ (t + 1) * (∑ i, C.birth (t + 1) i * C.rate i) ≤
      budget * gridRate H n := by
    calc
      _ ≤ 2 * auxiliaryCap T * (N * β * gridRate H 0) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (hcap t) (by norm_num)) hW
        · exact sum_nonneg (fun i _ ↦ mul_nonneg (P.birth_nonneg _ _) (P.rate_pos _).le)
        · unfold auxiliaryCap
          positivity
      _ = (2 * auxiliaryCap T * (2 : ℝ) ^ n * N * β) * gridRate H n := by rw [hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (gridRate_pos hH n).le
  have hbc := P.birth_cost_le g hg t (gridRate_pos hH n)
    (fun i ↦ (rate_bounds hH i).1) (by rw [show (∑ i, C.initial i) = 1 from total_initial])
    (by positivity : 0 ≤ budget) hweighted
  exact (P.step_movement g hg t).trans (add_le_add_left hbc _)

#print axioms outgoing_guarantee

end

end MovementRegret.CappedOutgoing
