import DelaySchedule
import WindowAccounts

/-!
# Explicit logarithmic budgets for the bounded-price construction
-/

namespace MovementRegret.MovementBudgets

open Finset DelaySchedule WindowAccounts

noncomputable section

def gridEnd (T : ℕ) : ℕ := 4 * height T + 6
def birthExponent (T : ℕ) : ℕ := 14 * height T + 24

def birthWeight (T : ℕ) : ℝ := 1 / (2 : ℝ) ^ birthExponent T

def logBudget (T : ℕ) : ℝ := 50 * (height T : ℝ)

theorem height_pos (T : ℕ) : 1 ≤ height T := by unfold height; omega

theorem level_le_logBudget (T : ℕ) : (levelCount T : ℝ) ≤ logBudget T := by
  have hh : (1 : ℝ) ≤ (height T : ℝ) := by exact_mod_cast height_pos T
  simp only [levelCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, logBudget]
  linarith

theorem birthWeight_pos (T : ℕ) : 0 < birthWeight T := by unfold birthWeight; positivity

theorem log_of_birthWeight_le (T : ℕ) : Real.log (2 / birthWeight T) ≤ logBudget T := by
  rw [birthWeight, div_div_eq_mul_div, div_one, mul_comm, ← pow_succ, Real.log_pow]
  have hlog : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((birthExponent T + 1 : ℕ) : ℝ) by positivity)
  have hh : (1 : ℝ) ≤ (height T : ℝ) := by exact_mod_cast height_pos T
  push_cast [birthExponent] at hmul
  push_cast [birthExponent, logBudget]
  linarith

theorem height_horizon (T : ℕ) : (T : ℝ) + 3 ≤ (2 : ℝ) ^ height T := by
  have hn : T + 3 < 2 ^ height T :=
    (Nat.log2_lt (by omega : T + 3 ≠ 0)).mp (by simp [height])
  exact_mod_cast hn.le

private theorem height_le_power (T : ℕ) : (height T : ℝ) ≤ (2 : ℝ) ^ height T := by
  exact_mod_cast (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)) (n := height T)).le

def auxiliaryCap (T : ℕ) : ℝ := 16 * ((2 : ℝ) ^ height T) ^ 3

theorem auxiliary_cap (T : ℕ) :
    ((levelCount T : ℝ) + 1) * ((T : ℝ) + 1) ^ 2 ≤ auxiliaryCap T := by
  let R := (2 : ℝ) ^ height T
  have hR : 1 ≤ R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hH : (height T : ℝ) ≤ R := height_le_power T
  have hT : (T : ℝ) + 1 ≤ R := by linarith [height_horizon T]
  have hl : (levelCount T : ℝ) + 1 ≤ 16 * R := by
    simp only [levelCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  calc
    _ ≤ (16 * R) * R ^ 2 := by gcongr
    _ = auxiliaryCap T := by unfold auxiliaryCap; change _ = 16 * R ^ 3; ring

theorem enough_rates (T : ℕ) :
    ((T : ℝ) + 3) * ((levelCount T : ℝ) + auxiliaryCap T) ≤
      (levelCount T : ℝ) * (2 : ℝ) ^ gridEnd T := by
  let R := (2 : ℝ) ^ height T
  have hR : 1 ≤ R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hR0 : 0 ≤ R := by linarith
  have hl : (levelCount T : ℝ) ≤ 8 * R := by
    simp only [levelCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [height_le_power T]
  have hl1 : 1 ≤ (levelCount T : ℝ) := by
    simp only [levelCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (height T)]
  have hR3 : R ≤ R ^ 3 := by
    calc
      R = R ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hsum : (levelCount T : ℝ) + auxiliaryCap T ≤ 24 * R ^ 3 := by
    change (levelCount T : ℝ) + 16 * R ^ 3 ≤ _
    linarith
  have hpow : (2 : ℝ) ^ gridEnd T = 64 * R ^ 4 := by
    simp only [gridEnd, pow_add, mul_comm 4 (height T), pow_mul]
    change R ^ 4 * (2 : ℝ) ^ 6 = 64 * R ^ 4
    ring
  have hsum0 : 0 ≤ (levelCount T : ℝ) + auxiliaryCap T := by
    unfold auxiliaryCap
    positivity
  calc
    _ ≤ R * (24 * R ^ 3) := mul_le_mul (height_horizon T) hsum hsum0 hR0
    _ = 24 * R ^ 4 := by ring
    _ ≤ 64 * R ^ 4 := by gcongr; norm_num
    _ ≤ _ := by rw [hpow]; simpa using mul_le_mul_of_nonneg_right hl1 (by positivity : 0 ≤ 64 * R ^ 4)

theorem account_card_bound (T : ℕ) :
    (Fintype.card (Account T (gridEnd T)) : ℝ) ≤ 64 * ((2 : ℝ) ^ height T) ^ 3 := by
  let R := (2 : ℝ) ^ height T
  have hR : 1 ≤ R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hT : (T : ℝ) + 1 ≤ R := by linarith [height_horizon T]
  have hN : (gridEnd T : ℝ) + 1 ≤ 16 * R := by
    simp only [gridEnd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [height_le_power T]
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hcard : Fintype.card (Account T (gridEnd T)) = 2 + (T + 1) * ((T + 1) * ((gridEnd T + 1) * 2)) := by
    simp [Account, Window]
  rw [hcard]
  push_cast
  calc
    _ ≤ 2 + R * (R * ((16 * R) * 2)) := by gcongr
    _ ≤ _ := by nlinarith

theorem birth_budgets (T : ℕ) :
    ((T : ℝ) + 1) * (Fintype.card (Account T (gridEnd T)) : ℝ) * birthWeight T ≤ 1 ∧
    2 * auxiliaryCap T * (2 : ℝ) ^ gridEnd T *
      (Fintype.card (Account T (gridEnd T)) : ℝ) * birthWeight T * ((T : ℝ) + 1) ≤ 1 := by
  let R := (2 : ℝ) ^ height T
  have hR : 1 ≤ R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by linarith
  have hbirth0 : 0 ≤ birthWeight T := (birthWeight_pos T).le
  have hT : (T : ℝ) + 1 ≤ R := by linarith [height_horizon T]
  have hcard := account_card_bound T
  change (Fintype.card (Account T (gridEnd T)) : ℝ) ≤ 64 * R ^ 3 at hcard
  have hpow : (2 : ℝ) ^ gridEnd T = 64 * R ^ 4 := by
    simp only [gridEnd, pow_add, mul_comm 4 (height T), pow_mul]
    change R ^ 4 * (2 : ℝ) ^ 6 = 64 * R ^ 4
    ring
  have hbirth : birthWeight T = 1 / ((16777216 : ℝ) * R ^ 14) := by
    simp only [birthWeight, birthExponent, pow_add, mul_comm 14 (height T), pow_mul]
    change 1 / (R ^ 14 * (2 : ℝ) ^ 24) = _
    rw [mul_comm]
    norm_num
  have hpowle {k : ℕ} (hk : k ≤ 14) : R ^ k ≤ R ^ 14 := pow_le_pow_right₀ hR hk
  constructor
  · calc
      _ ≤ R * (64 * R ^ 3) * birthWeight T := by gcongr
      _ ≤ 1 := by
        rw [hbirth, mul_one_div, div_le_iff₀ (by positivity), one_mul]
        nlinarith only [hpowle (by decide : 4 ≤ 14), pow_nonneg hRpos.le 14]
  · calc
      _ ≤ 2 * (16 * R ^ 3) * (64 * R ^ 4) * (64 * R ^ 3) * birthWeight T * R := by
        rw [hpow]
        change 2 * (16 * R ^ 3) * (64 * R ^ 4) * _ * _ * _ ≤ _
        gcongr
      _ ≤ 1 := by
        rw [hbirth]
        have heq : (2 : ℝ) * (16 * R ^ 3) * (64 * R ^ 4) * (64 * R ^ 3) *
            (1 / (16777216 * R ^ 14)) * R = 131072 * R ^ 11 / (16777216 * R ^ 14) := by ring
        rw [heq, div_le_iff₀ (by positivity), one_mul]
        nlinarith only [hpowle (by decide : 11 ≤ 14), pow_nonneg hRpos.le 14]

end

end MovementRegret.MovementBudgets
