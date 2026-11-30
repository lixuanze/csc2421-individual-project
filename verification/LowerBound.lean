import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower bound for interval-local regret

The report's schedule has `K` blocks of `2 * m` rounds. The first half of each block
uses a unary loss, and the second half uses a loss on the action `m` rounds earlier.
The formalization uses one-based round numbers with zero-based block and pair indices.
-/

namespace MovementRegret.LowerBound

open Filter
open scoped BigOperators Topology

def firstRound (m k j : ℕ) : ℕ := 2 * m * k + j + 1

def laterRound (m k j : ℕ) : ℕ := firstRound m k j + m

def memoryLength (m t : ℕ) : ℕ := if m ≤ (t - 1) % (2 * m) then m else 0

theorem laterRound_sub_memory (m k j : ℕ) :
    laterRound m k j - m = firstRound m k j := by
  simp [laterRound]

theorem memoryLength_admissible (m t : ℕ) :
    memoryLength m t ∈ ({0, m} : Set ℕ) ∧ memoryLength m t ≤ t - 1 := by
  by_cases h : m ≤ (t - 1) % (2 * m)
  · simpa [memoryLength, h] using h.trans (Nat.mod_le (t - 1) (2 * m))
  · simp [memoryLength, h]

theorem memoryLength_firstRound (m k j : ℕ) (hj : j < m) :
    memoryLength m (firstRound m k j) = 0 := by
  have hj' : j < 2 * m := by omega
  have hindex : firstRound m k j - 1 = j + (2 * m) * k := by
    unfold firstRound
    omega
  simp [memoryLength, hindex, Nat.mod_eq_of_lt hj', not_le_of_gt hj]

theorem memoryLength_laterRound (m k j : ℕ) (hj : j < m) :
    memoryLength m (laterRound m k j) = m := by
  have hj' : j + m < 2 * m := by omega
  have hindex : laterRound m k j - 1 = (j + m) + (2 * m) * k := by
    unfold laterRound firstRound
    omega
  simp [memoryLength, hindex, Nat.mod_eq_of_lt hj']

theorem pairedRounds_in_horizon (m K k j : ℕ) (hk : k < K) (hj : j < m) :
    1 ≤ firstRound m k j ∧ laterRound m k j ≤ 2 * m * K := by
  constructor
  · simp [firstRound]
  · calc
      laterRound m k j ≤ 2 * m * (k + 1) := by
        simp only [laterRound, firstRound, Nat.mul_succ]
        omega
      _ ≤ 2 * m * K := Nat.mul_le_mul_left _ (by omega)

theorem horizon_round_is_paired (m K t : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (hT : t ≤ 2 * m * K) :
    ∃ k < K, ∃ j < m, t = firstRound m k j ∨ t = laterRound m k j := by
  let k := (t - 1) / (2 * m)
  let r := (t - 1) % (2 * m)
  have hdiv : r + 2 * m * k = t - 1 := Nat.mod_add_div (t - 1) (2 * m)
  have hr : r < 2 * m := Nat.mod_lt _ (by omega)
  have hk : k < K := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (2 * m) h
    omega
  refine ⟨k, hk, ?_⟩
  by_cases hrm : r < m
  · exact ⟨r, hrm, Or.inl (by unfold firstRound; omega)⟩
  · refine ⟨r - m, by omega, Or.inr ?_⟩
    unfold laterRound firstRound
    omega

theorem firstRound_eq_iff (m : ℕ) {k k' j j' : ℕ} (hj : j < m) (hj' : j' < m) :
    firstRound m k j = firstRound m k' j' ↔ k = k' ∧ j = j' := by
  constructor
  · intro h
    have hk : k = k' := by
      rcases lt_trichotomy k k' with hlt | heq | hgt
      · have hle := Nat.mul_le_mul_left (2 * m) hlt
        simp only [Nat.mul_succ] at hle
        unfold firstRound at h
        omega
      · exact heq
      · have hle := Nat.mul_le_mul_left (2 * m) hgt
        simp only [Nat.mul_succ] at hle
        unfold firstRound at h
        omega
    subst k'
    unfold firstRound at h
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem laterRound_eq_iff (m : ℕ) {k k' j j' : ℕ} (hj : j < m) (hj' : j' < m) :
    laterRound m k j = laterRound m k' j' ↔ k = k' ∧ j = j' := by
  simpa only [laterRound, Nat.add_right_cancel_iff] using firstRound_eq_iff m hj hj'

theorem firstRound_ne_laterRound (m : ℕ) {k k' j j' : ℕ} (hj : j < m) (hj' : j' < m) :
    firstRound m k j ≠ laterRound m k' j' := by
  intro h
  have hs := congrArg (memoryLength m) h
  rw [memoryLength_firstRound m k j hj, memoryLength_laterRound m k' j' hj'] at hs
  omega

noncomputable def firstLoss (x : ℝ) : ℝ := (1 - x) / 4

noncomputable def laterLoss (x : ℝ) : ℝ := (1 + x) / 2

theorem firstLoss_mem_Icc (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    firstLoss x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> unfold firstLoss <;> linarith [hx.1, hx.2]

theorem laterLoss_mem_Icc (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    laterLoss x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> unfold laterLoss <;> linarith [hx.1, hx.2]

theorem firstLoss_lipschitz (x y : ℝ) : |firstLoss x - firstLoss y| ≤ |x - y| := by
  have h : firstLoss x - firstLoss y = -(x - y) / 4 := by unfold firstLoss; ring
  rw [h, abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  linarith [abs_nonneg (x - y)]

theorem laterLoss_lipschitz (x y : ℝ) : |laterLoss x - laterLoss y| ≤ |x - y| := by
  have h : laterLoss x - laterLoss y = (x - y) / 2 := by unfold laterLoss; ring
  rw [h, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith [abs_nonneg (x - y)]

theorem firstLoss_affine (a x y : ℝ) :
    firstLoss (a * x + (1 - a) * y) = a * firstLoss x + (1 - a) * firstLoss y := by
  unfold firstLoss
  ring

theorem laterLoss_affine (a x y : ℝ) :
    laterLoss (a * x + (1 - a) * y) = a * laterLoss x + (1 - a) * laterLoss y := by
  unfold laterLoss
  ring

noncomputable def localLoss (m k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, firstLoss (x (firstRound m k j))

noncomputable def horizonLoss (m K : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m,
    (firstLoss (x (firstRound m k j)) + laterLoss (x (laterRound m k j - m)))

theorem localLoss_const (m k : ℕ) (u : ℝ) :
    localLoss m k (fun _ ↦ u) = (m : ℝ) * ((1 - u) / 4) := by
  simp [localLoss, firstLoss, nsmul_eq_mul]

theorem horizonLoss_const (m K : ℕ) (u : ℝ) :
    horizonLoss m K (fun _ ↦ u) = (K : ℝ) * (m : ℝ) * ((3 + u) / 4) := by
  have hpair : firstLoss u + laterLoss u = (3 + u) / 4 := by
    unfold firstLoss laterLoss
    ring
  simp [horizonLoss, hpair, nsmul_eq_mul, mul_assoc]

/-- The constant `+1` attains the local benchmark of zero. -/
theorem localBenchmark (m k : ℕ) :
    IsLeast ((fun u : ℝ ↦ localLoss m k (fun _ ↦ u)) '' Set.Icc (-1 : ℝ) 1) 0 := by
  refine ⟨⟨1, by norm_num, by simp [localLoss_const]⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change 0 ≤ localLoss m k (fun _ ↦ u)
  rw [localLoss_const]
  exact mul_nonneg (Nat.cast_nonneg m) (div_nonneg (sub_nonneg.mpr hu.2) (by norm_num))

/-- The constant `-1` attains the horizon benchmark of one half per pair. -/
theorem horizonBenchmark (m K : ℕ) :
    IsLeast ((fun u : ℝ ↦ horizonLoss m K (fun _ ↦ u)) '' Set.Icc (-1 : ℝ) 1)
      ((K : ℝ) * (m : ℝ) / 2) := by
  refine ⟨⟨-1, by norm_num, ?_⟩, ?_⟩
  · change horizonLoss m K (fun _ ↦ -1) = _
    rw [horizonLoss_const]
    ring
  · rintro _ ⟨u, hu, rfl⟩
    change _ ≤ horizonLoss m K (fun _ ↦ u)
    rw [horizonLoss_const]
    have hfactor : (1 : ℝ) / 2 ≤ (3 + u) / 4 := by linarith [hu.1]
    simpa [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_left hfactor (mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg m))

noncomputable def localRegret (m k : ℕ) (x : ℕ → ℝ) : ℝ :=
  localLoss m k x - localLoss m k (fun _ ↦ 1)

noncomputable def horizonRegret (m K : ℕ) (x : ℕ → ℝ) : ℝ :=
  horizonLoss m K x - horizonLoss m K (fun _ ↦ -1)

theorem localRegret_eq_sum (m k : ℕ) (x : ℕ → ℝ) :
    localRegret m k x = ∑ j ∈ Finset.range m, (1 - x (firstRound m k j)) / 4 := by
  simp [localRegret, localLoss_const, localLoss, firstLoss]

theorem horizonRegret_eq_sum (m K : ℕ) (x : ℕ → ℝ) :
    horizonRegret m K x =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m, (1 + x (firstRound m k j)) / 4 := by
  unfold horizonRegret horizonLoss
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [laterRound_sub_memory, firstLoss, laterLoss]
  ring

/-- One action sequence cannot make both sides of the report's regret tradeoff small. -/
theorem regret_tradeoff (m K : ℕ) (x : ℕ → ℝ) :
    horizonRegret m K x + (∑ k ∈ Finset.range K, localRegret m k x) = (K : ℝ) * (m : ℝ) / 2 := by
  rw [horizonRegret_eq_sum]
  simp_rw [localRegret_eq_sum]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m, (1 : ℝ) / 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = _ := by simp [nsmul_eq_mul, mul_assoc, div_eq_mul_inv]

theorem exists_large_local_regret (m K : ℕ) (hK : 0 < K) (x : ℕ → ℝ) :
    ∃ k < K, (m : ℝ) / 2 - horizonRegret m K x / (K : ℝ) ≤ localRegret m k x := by
  let threshold := (m : ℝ) / 2 - horizonRegret m K x / (K : ℝ)
  by_contra! hsmall
  have hsum : (∑ k ∈ Finset.range K, localRegret m k x) <
      ∑ _k ∈ Finset.range K, threshold :=
    Finset.sum_lt_sum (fun k hk ↦ (hsmall k (Finset.mem_range.mp hk)).le)
      ⟨0, Finset.mem_range.mpr hK, hsmall 0 hK⟩
  have hKreal : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hthreshold : (K : ℝ) * threshold = (K : ℝ) * (m : ℝ) / 2 - horizonRegret m K x := by
    dsimp [threshold]
    field_simp
    ring
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hthreshold] at hsum
  linarith [regret_tradeoff m K x]

/-- Finite obstruction to all local and global regrets having simultaneously small means. -/
theorem no_small_normalized_regrets (m K : ℕ) (hm : 0 < m) (hK : 0 < K) (x : ℕ → ℝ)
    {localRate horizonRate : ℝ} (hrates : localRate + horizonRate < 1 / 2)
    (hLocal : ∀ k < K, localRegret m k x ≤ (m : ℝ) * localRate)
    (hGlobal : horizonRegret m K x ≤ (K : ℝ) * (m : ℝ) * horizonRate) : False := by
  have hsum := Finset.sum_le_sum (s := Finset.range K)
    (fun k hk ↦ hLocal k (Finset.mem_range.mp hk))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hsum
  have hprod : 0 < (K : ℝ) * (m : ℝ) := by positivity
  have hstrict := mul_lt_mul_of_pos_left hrates hprod
  rw [mul_add] at hstrict
  linarith [regret_tradeoff m K x]

/-- For the report's choice `K = m²`, both normalized upper bounds cannot vanish. -/
theorem no_vanishing_normalized_regrets (x : ℕ → ℕ → ℝ) {localRate horizonRate : ℕ → ℝ}
    (hLocalRate : Tendsto localRate atTop (𝓝 0)) (hHorizonRate : Tendsto horizonRate atTop (𝓝 0))
    (hLocal : ∀ᶠ m in atTop, ∀ k < m ^ 2, localRegret m k (x m) ≤ (m : ℝ) * localRate m)
    (hGlobal : ∀ᶠ m in atTop,
      horizonRegret m (m ^ 2) (x m) ≤ ((m ^ 2 : ℕ) : ℝ) * (m : ℝ) * horizonRate m) : False := by
  have hRate : Tendsto (fun m ↦ localRate m + horizonRate m) atTop (𝓝 0) := by
    simpa using hLocalRate.add hHorizonRate
  have hSmall : ∀ᶠ m in atTop, localRate m + horizonRate m < 1 / 2 :=
    hRate.eventually (gt_mem_nhds (by norm_num))
  have hImpossible : ∀ᶠ _m : ℕ in atTop, False := by
    filter_upwards [eventually_gt_atTop 0, hSmall, hLocal, hGlobal] with m hm hs hl hg
    exact no_small_normalized_regrets m (m ^ 2) hm (pow_pos hm _) (x m) hs hl hg
  obtain ⟨_, h⟩ := hImpossible.exists
  exact h

private noncomputable def logRate (C p : ℝ) (m : ℕ) : ℝ :=
  C * Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ p / (m : ℝ) ^ (1 / 2 : ℝ)

private theorem logRate_tendsto_zero (C p : ℝ) : Tendsto (logRate C p) atTop (𝓝 0) := by
  have hInput : Tendsto (fun m : ℕ ↦ (4 : ℝ) * (m : ℝ) ^ (3 : ℕ)) atTop atTop :=
    (tendsto_const_mul_pow_atTop (by decide) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hRatio :=
    (isLittleO_log_rpow_rpow_atTop (s := 1 / 6) p (by norm_num)).tendsto_div_nhds_zero.comp
      hInput
  have hScale : Tendsto
      (fun m : ℕ ↦ (C * (4 : ℝ) ^ (1 / 6 : ℝ)) *
        (Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ p / (4 * (m : ℝ) ^ (3 : ℕ)) ^ (1 / 6 : ℝ)))
      atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hRatio
  apply hScale.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hDenominator : (4 * (m : ℝ) ^ (3 : ℕ)) ^ (1 / 6 : ℝ) =
      (4 : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
    congr 1
    calc
      _ = ((m : ℝ) ^ (3 : ℝ)) ^ (1 / 6 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = (m : ℝ) ^ (3 * (1 / 6) : ℝ) := (Real.rpow_mul hmReal.le _ _).symm
      _ = _ := by norm_num
  rw [hDenominator, logRate]
  have hFour : (4 : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hHalf : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmReal _).ne'
  field_simp
  ring

/-- The two polylogarithmic rates in the report cannot hold for a single family of action paths. -/
theorem no_logarithmic_localization (x : ℕ → ℕ → ℝ) (CL pL CG pG : ℝ)
    (hLocal : ∀ᶠ m in atTop, ∀ k < m ^ 2,
      localRegret m k (x m) ≤ CL * (m : ℝ) ^ (1 / 2 : ℝ) *
        Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ pL)
    (hGlobal : ∀ᶠ m in atTop,
      horizonRegret m (m ^ 2) (x m) ≤ CG * (m : ℝ) ^ (5 / 2 : ℝ) *
        Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ pG) : False := by
  apply no_vanishing_normalized_regrets x (logRate_tendsto_zero CL pL)
    (logRate_tendsto_zero CG pG)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hLocal] with m hm hl
    have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hHalf : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmReal _).ne'
    have hSquare : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
      rw [← Real.rpow_add hmReal]
      norm_num
    intro k hk
    apply (hl k hk).trans_eq
    unfold logRate
    rw [← mul_div_assoc, eq_div_iff hHalf]
    linear_combination CL * Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ pL * hSquare
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hGlobal] with m hm hg
    have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hHalf : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmReal _).ne'
    have hCube : (m : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_add hmReal,
        show (5 / 2 : ℝ) + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    apply hg.trans_eq
    unfold logRate
    rw [← mul_div_assoc, eq_div_iff hHalf, Nat.cast_pow]
    linear_combination CG * Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ pG * hCube

private theorem fullRate_le_simplified (m : ℝ) (hm : 1 ≤ m) :
    (1 + m) * Real.sqrt (2 * m ^ (3 : ℕ)) + m ^ (2 : ℕ) ≤ 4 * m ^ (5 / 2 : ℝ) := by
  have hmPos : 0 < m := zero_lt_one.trans_le hm
  have hs : 1 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hmPos.le]
    simpa using hm
  have hs2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hfactor : Real.sqrt (2 * m ^ (3 : ℕ)) = Real.sqrt 2 * m * Real.sqrt m := by
    rw [show 2 * m ^ (3 : ℕ) = 2 * (m ^ (2 : ℕ) * m) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg m),
      Real.sqrt_sq hmPos.le]
    ring
  have hrpow : m ^ (5 / 2 : ℝ) = m ^ (2 : ℕ) * Real.sqrt m := by
    rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add hmPos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hfactor, hrpow]
  calc
    _ ≤ (2 * m) * ((3 / 2 : ℝ) * m * Real.sqrt m) + m ^ (2 : ℕ) * Real.sqrt m := by
      gcongr
      · linarith
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (sq_nonneg m)
    _ = _ := by ring

/-- The original proposed rate fails on the two-half block instances with `T = 2 * m³`. -/
theorem no_proposed_rate (x : ℕ → ℕ → ℝ) (C p : ℝ) (hC : 0 ≤ C)
    (hLocal : ∀ᶠ m in atTop, ∀ k < m ^ 2,
      localRegret m k (x m) ≤ C * Real.sqrt (m : ℝ) *
        Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ p)
    (hGlobal : ∀ᶠ m in atTop,
      horizonRegret m (m ^ 2) (x m) ≤
        C * ((1 + (m : ℝ)) * Real.sqrt (2 * (m : ℝ) ^ (3 : ℕ)) + (m : ℝ) ^ (2 : ℕ)) *
          Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ p) : False := by
  refine no_logarithmic_localization x C p (4 * C) p ?_ ?_
  · simpa only [Real.sqrt_eq_rpow] using hLocal
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hGlobal] with m hm hg
    have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hLog : 0 ≤ Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ p := by
      apply Real.rpow_nonneg
      apply Real.log_nonneg
      calc
        (1 : ℝ) ≤ 4 * (1 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ _ := by gcongr
    apply hg.trans
    calc
      _ ≤ C * (4 * (m : ℝ) ^ (5 / 2 : ℝ)) * Real.log (4 * (m : ℝ) ^ (3 : ℕ)) ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fullRate_le_simplified _ hmReal) hC)
          hLog
      _ = _ := by ring

end MovementRegret.LowerBound
