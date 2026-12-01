import DelayedMovement
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The concrete dyadic delay schedule

The source rounds are `0` through `T`. The terminal edge `T + 1` has price zero.
The rounding floor is the inverse square of the number of physical rounds. Rounding
uses a power-of-two denominator and a finite dyadic grid. The delivered
gradient is causal as a function of the observed source gradients.
-/

namespace CSC2421.DelaySchedule

open Finset DelayedMovement

def height (T : ℕ) : ℕ := (T + 3).log2 + 1

def levelCount (T : ℕ) : ℕ := 4 * height T + 1

def scale (T : ℕ) : ℕ := 2 ^ (2 * height T)

noncomputable def floorTerm (T : ℕ) : ℝ := 1 / ((T : ℝ)+1)^2

noncomputable def scaledTarget (price h : ℕ → ℝ) (T s : ℕ) : ℝ :=
  (scale T : ℝ) * (price s + |h s| + floorTerm T)

/-- Take the ceiling to the next power of two, retaining a point already on the grid. -/
noncomputable def roundIndex (z : ℝ) : ℕ :=
  let j := (Nat.floor z).log2
  if z ≤ (2 : ℝ) ^ j then j else j + 1

noncomputable def threshold (price h : ℕ → ℝ) (T s : ℕ) : ℝ :=
  (2 : ℝ) ^ roundIndex (scaledTarget price h T s) / (scale T : ℝ)

noncomputable def thresholdLevels (T : ℕ) : Finset ℝ :=
  (range (levelCount T)).image (fun j ↦ (2 : ℝ) ^ j / (scale T : ℝ))

structure BoundedInput (price h : ℕ → ℝ) (T : ℕ) : Prop where
  nonneg : ∀ s ≤ T, 0 ≤ price s
  price_le : ∀ s ≤ T, price s ≤ ((T : ℝ) + 1) ^ 2
  slope_le : ∀ s ≤ T, |h s| ≤ 1
  terminal : price (T + 1) = 0

private theorem lt_height_power (T : ℕ) : T + 3 < 2 ^ height T := by
  exact (Nat.log2_lt (by omega : T + 3 ≠ 0)).mp (by simp [height])

theorem scale_pos (T : ℕ) : (0 : ℝ) < (scale T : ℝ) := by
  unfold scale
  positivity

theorem floorTerm_pos (T : ℕ) : 0 < floorTerm T := by unfold floorTerm; positivity

theorem floorTerm_mul_le_one (T : ℕ) : floorTerm T * ((T : ℝ) + 1) ≤ 1 := by
  rw [floorTerm, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) T, sq_nonneg (T:ℝ)]

private theorem floorTerm_le_one (T : ℕ) : floorTerm T ≤ 1 := by
  rw [floorTerm, div_le_iff₀ (by positivity), one_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) T, sq_nonneg (T:ℝ)]

private theorem scaledTarget_ge_one (price h : ℕ → ℝ) (T s : ℕ) (hp : 0 ≤ price s) :
    1 ≤ scaledTarget price h T s := by
  have hbase : T+1 ≤ 2 ^ height T := (show T+1 ≤ T+3 by omega).trans (lt_height_power T).le
  have hscale : (T+1)^2 ≤ scale T := by
    dsimp only [scale]
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hbase _
  have hs : ((T : ℝ)+1)^2 ≤ (scale T : ℝ) := by exact_mod_cast hscale
  have hfloor : 1 ≤ (scale T : ℝ)*floorTerm T := by
    rw [floorTerm,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact hs
  unfold scaledTarget
  exact hfloor.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg hp (abs_nonneg _))) (scale_pos T).le)

private theorem scaledTarget_eq (price h : ℕ → ℝ) (T s : ℕ) :
    scaledTarget price h T s = (price s + |h s| + floorTerm T) * (scale T : ℝ) := by
  exact mul_comm _ _

private theorem floor_pos (z : ℝ) (hz : 1 ≤ z) : Nat.floor z ≠ 0 := by
  have h : 1 ≤ Nat.floor z := Nat.le_floor (by simpa using hz)
  omega

private theorem lower_power (z : ℝ) (hz : 1 ≤ z) : (2 : ℝ) ^ (Nat.floor z).log2 ≤ z := by
  have h : (2 : ℝ) ^ (Nat.floor z).log2 ≤ (Nat.floor z : ℝ) := by
    exact_mod_cast Nat.log2_self_le (floor_pos z hz)
  exact h.trans (Nat.floor_le (by linarith))

private theorem upper_power (z : ℝ) (hz : 1 ≤ z) : z < (2 : ℝ) ^ ((Nat.floor z).log2 + 1) := by
  have hn : Nat.floor z < 2 ^ ((Nat.floor z).log2 + 1) :=
    (Nat.log2_lt (floor_pos z hz)).mp (Nat.lt_succ_self _)
  have h : (Nat.floor z : ℝ) + 1 ≤ (2 : ℝ) ^ ((Nat.floor z).log2 + 1) := by
    exact_mod_cast Nat.succ_le_of_lt hn
  exact (Nat.lt_floor_add_one z).trans_le h

theorem roundIndex_bounds (z : ℝ) (hz : 1 ≤ z) :
    z ≤ (2 : ℝ) ^ roundIndex z ∧ (2 : ℝ) ^ roundIndex z < 2 * z := by
  unfold roundIndex
  dsimp only
  split_ifs with hp
  · exact ⟨hp, by linarith [lower_power z hz]⟩
  · refine ⟨(upper_power z hz).le, ?_⟩
    rw [pow_succ]
    linarith [lt_of_not_ge hp]

theorem roundIndex_minimal (z : ℝ) (hz : 1 ≤ z) {e : ℕ} (he : z ≤ (2 : ℝ) ^ e) :
    roundIndex z ≤ e := by
  unfold roundIndex
  dsimp only
  split_ifs with hp
  · by_contra! h
    have hlt : (2 : ℝ) ^ e < (2 : ℝ) ^ (Nat.floor z).log2 := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) h
    exact (hlt.trans_le (lower_power z hz)).not_le he
  · by_contra! h
    have hle : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (Nat.floor z).log2 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : e ≤ _)
    exact hp (he.trans hle)

theorem threshold_bounds (price h : ℕ → ℝ) (T s : ℕ) (hp : 0 ≤ price s) :
    price s + |h s| + floorTerm T ≤ threshold price h T s ∧
      threshold price h T s < 2 * (price s + |h s| + floorTerm T) := by
  have hr := roundIndex_bounds (scaledTarget price h T s) (scaledTarget_ge_one price h T s hp)
  unfold threshold
  constructor
  · apply (le_div_iff₀ (scale_pos T)).2
    rw [← scaledTarget_eq]
    exact hr.1
  · apply (div_lt_iff₀ (scale_pos T)).2
    rw [mul_assoc, ← scaledTarget_eq]
    exact hr.2

/-- The queue threshold is exactly the smallest integer power of two covering the
physical fee, source magnitude and inverse-square floor. Negative exponents are allowed. -/
theorem least_dyadic (price h : ℕ → ℝ) (T s : ℕ) (hp : 0 ≤ price s) :
    ∃ j : ℤ, threshold price h T s = (2 : ℝ)^j ∧
      price s + |h s| + 1 / ((T : ℝ)+1)^2 ≤ (2 : ℝ)^j ∧
      ∀ k : ℤ, price s + |h s| + 1 / ((T : ℝ)+1)^2 ≤ (2 : ℝ)^k → j ≤ k := by
  let e := roundIndex (scaledTarget price h T s)
  let j : ℤ := (e : ℤ) - ((2 * height T : ℕ) : ℤ)
  have hdy : threshold price h T s = (2 : ℝ)^j := by
    dsimp only [threshold,j,e]
    rw [zpow_natCast_sub_natCast₀ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [scale,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨hl,hu⟩ := threshold_bounds price h T s hp
  rw [hdy] at hl hu
  refine ⟨j,hdy,hl,?_⟩
  intro k hk
  change price s + |h s| + floorTerm T ≤ (2:ℝ)^k at hk
  by_contra! hkj
  have hpow := zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show k+1 ≤ j by omega)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hpow
  linarith only [hpow,hu,hk]

theorem threshold_pos (price h : ℕ → ℝ) (T s : ℕ) : 0 < threshold price h T s := by
  unfold threshold
  exact div_pos (by positivity) (scale_pos T)

theorem threshold_mem_levels {price h : ℕ → ℝ} {T s : ℕ}
    (input : BoundedInput price h T) (hs : s ≤ T) : threshold price h T s ∈ thresholdLevels T := by
  classical
  unfold threshold thresholdLevels
  apply mem_image_of_mem
  rw [mem_range]
  have hz := scaledTarget_ge_one price h T s (input.nonneg s hs)
  have hle : scaledTarget price h T s ≤ ((scale T * (T + 3) ^ 2 : ℕ) : ℝ) := by
    unfold scaledTarget
    push_cast
    have hm : price s + |h s| + 1 ≤ ((T : ℝ) + 3) ^ 2 := by
      nlinarith [input.price_le s hs, input.slope_le s hs, Nat.cast_nonneg (α := ℝ) T]
    exact mul_le_mul_of_nonneg_left
      ((add_le_add_left (floorTerm_le_one T) _).trans hm) (scale_pos T).le
  have hNat : Nat.floor (scaledTarget price h T s) < 2 ^ (4 * height T) := by
    calc
      _ ≤ scale T * (T + 3) ^ 2 := Nat.floor_le_of_le hle
      _ < scale T * (2 ^ height T) ^ 2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (lt_height_power T) (by decide))
        (by unfold scale; positivity)
      _ = _ := by unfold scale; rw [← pow_mul, ← pow_add]; congr 1; omega
  have he : (Nat.floor (scaledTarget price h T s)).log2 < 4 * height T :=
    (Nat.log2_lt (floor_pos _ hz)).mpr hNat
  unfold roundIndex levelCount
  dsimp only
  split_ifs <;> omega

theorem thresholdLevels_card_le (T : ℕ) : (thresholdLevels T).card ≤ levelCount T := by
  simpa [thresholdLevels] using
    (card_image_le (s := range (levelCount T))
      (f := fun j ↦ (2 : ℝ) ^ j / (scale T : ℝ)))

theorem levelCount_logarithmic (T : ℕ) (hT : 1 ≤ T) :
    levelCount T ≤ 4 * T.log2 + 13 := by
  have ht : T < 2 ^ (T.log2 + 1) :=
    (Nat.log2_lt (by omega : T ≠ 0)).mp (Nat.lt_succ_self _)
  have hNat : T + 3 < 2 ^ (T.log2 + 3) := by
    calc
      T + 3 ≤ 4 * T := by omega
      _ < 4 * 2 ^ (T.log2 + 1) := Nat.mul_lt_mul_of_pos_left ht (by decide)
      _ = _ := by
        rw [show T.log2 + 3 = 2 + (T.log2 + 1) by omega, pow_add (2 : ℕ) 2]
        norm_num
  have hLog : (T + 3).log2 < T.log2 + 3 :=
    (Nat.log2_lt (by omega : T + 3 ≠ 0)).mpr hNat
  unfold levelCount height
  omega

private theorem terminalAffordable (price h : ℕ → ℝ) (T : ℕ)
    (hz : price (T + 1) = 0) : ∀ s ≤ T, price (T + 1) ≤ threshold price h T s := by
  intro s _
  rw [hz]
  exact (threshold_pos price h T s).le

noncomputable def release (price h : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0) : ℕ → ℕ :=
  earliestRelease price (threshold price h T) T (terminalAffordable price h T hz)

theorem release_rule (price h : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0) :
    ReleaseRule price (threshold price h T) T (release price h T hz) :=
  earliestRelease_rule price (threshold price h T) T (terminalAffordable price h T hz)

noncomputable def gradient (price h : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0) (t : ℕ) : ℝ :=
  deliveredGradient (release price h T hz) h t

private theorem source_price_le_threshold {price h : ℕ → ℝ} {T s : ℕ}
    (input : BoundedInput price h T) (hs : s ≤ T) : price s ≤ threshold price h T s := by
  have hlow := (threshold_bounds price h T s (input.nonneg s hs)).1
  linarith [abs_nonneg (h s), floorTerm_pos T]

private theorem slope_le_threshold {price h : ℕ → ℝ} {T s : ℕ}
    (input : BoundedInput price h T) (hs : s ≤ T) : |h s| ≤ threshold price h T s := by
  have hlow := (threshold_bounds price h T s (input.nonneg s hs)).1
  linarith [input.nonneg s hs, floorTerm_pos T]

theorem concrete_pending_card_le {price h : ℕ → ℝ} {T t : ℕ}
    (input : BoundedInput price h T) (ht : t ≤ T) :
    (pending (release price h T input.terminal) t).card ≤ levelCount T :=
  (pending_card_le (release_rule price h T input.terminal)
    (fun _ hs ↦ source_price_le_threshold input hs) (thresholdLevels T)
    (fun _ hs ↦ threshold_mem_levels input hs) ht).trans (thresholdLevels_card_le T)

theorem concrete_batch_card_le {price h : ℕ → ℝ} {T t : ℕ}
    (input : BoundedInput price h T) (ht : t ≤ T) :
    (batch (release price h T input.terminal) t).card ≤ levelCount T :=
  (card_le_card (batch_le_pending _ _)).trans (concrete_pending_card_le input ht)

theorem gradient_bound {price h : ℕ → ℝ} {T t : ℕ}
    (input : BoundedInput price h T) (ht : t ≤ T) :
    |gradient price h T input.terminal t| ≤ (levelCount T : ℝ) :=
  deliveredGradient_bound _ h t (levelCount T)
    (fun s hs ↦ input.slope_le s (hs.trans ht)) (concrete_pending_card_le input ht)

theorem gradient_square_le {price h : ℕ → ℝ} {T t : ℕ}
    (input : BoundedInput price h T) (ht : t ≤ T) :
    gradient price h T input.terminal t ^ 2 ≤ (levelCount T : ℝ) *
      ∑ s ∈ batch (release price h T input.terminal) t, h s ^ 2 :=
  deliveredGradient_square_le _ h t (levelCount T) (concrete_pending_card_le input ht)

theorem threshold_congr_at (price h h' : ℕ → ℝ) (T s : ℕ) (he : h s = h' s) :
    threshold price h T s = threshold price h' T s := by
  simp [threshold, scaledTarget, he]

theorem release_congr_at (price h h' : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0)
    {s : ℕ} (hs : s ≤ T) (he : h s = h' s) : release price h T hz s = release price h' T hz s := by
  have hr := release_rule price h T hz
  have hr' := release_rule price h' T hz
  have ht := threshold_congr_at price h h' T s he
  apply le_antisymm
  · by_contra! hlt
    have hw := hr.waiting s hs _ (hr'.after s hs) hlt
    exact (hw.trans_le ((hr'.affordable s hs).trans_eq ht.symm)).false
  · by_contra! hlt
    have hw := hr'.waiting s hs _ (hr.after s hs) hlt
    exact (hw.trans_le ((hr.affordable s hs).trans_eq ht)).false

/-- With the price schedule fixed, the delivered gradient depends only on feedback through `t`. -/
theorem gradient_causal (price h h' : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0)
    {t : ℕ} (ht : t ≤ T) (hAgree : ∀ s ≤ t, h s = h' s) :
    gradient price h T hz t = gradient price h' T hz t := by
  have hBatch : batch (release price h T hz) t = batch (release price h' T hz) t := by
    ext s
    simp only [batch, mem_filter, mem_range]
    constructor <;> rintro ⟨hst, hr⟩ <;> refine ⟨hst, ?_⟩
    · rw [← release_congr_at price h h' T hz (by omega) (hAgree s (by omega))]
      exact hr
    · rw [release_congr_at price h h' T hz (by omega) (hAgree s (by omega))]
      exact hr
  unfold gradient deliveredGradient
  rw [← hBatch]
  apply sum_congr rfl
  intro s hs
  simp only [batch, mem_filter, mem_range] at hs
  exact hAgree s (by omega)

theorem release_after_horizon (price h : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0)
    {s : ℕ} (hs : T < s) : release price h T hz s = s + 1 := by
  simp [release, earliestRelease, Nat.not_le_of_lt hs]

theorem gradient_after_horizon (price h : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0)
    {t : ℕ} (ht : T < t) : gradient price h T hz t = h t := by
  have hBatch : batch (release price h T hz) t = {t} := by
    ext s
    simp only [batch, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, hr⟩
      by_cases hs : s ≤ T
      · have hterminal := (release_rule price h T hz).terminal s hs
        omega
      · have hnext := release_after_horizon price h T hz (by omega : T < s)
        omega
    · rintro rfl
      exact ⟨Nat.lt_succ_self _, release_after_horizon price h T hz ht⟩
  simp [gradient, deliveredGradient, hBatch]

/-- For a fixed price schedule, the delivered gradient is causal at every natural-numbered round. -/
theorem gradient_causal_all (price h h' : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0)
    {t : ℕ} (hAgree : ∀ s ≤ t, h s = h' s) :
    gradient price h T hz t = gradient price h' T hz t := by
  by_cases ht : t ≤ T
  · exact gradient_causal price h h' T hz ht hAgree
  · rw [gradient_after_horizon price h T hz (by omega),
      gradient_after_horizon price h' T hz (by omega)]
    exact hAgree t le_rfl

/-- A pending slope is emitted exactly when its first affordable edge is processed. -/
theorem release_eq_iff (price h : ℕ → ℝ) (T : ℕ) (hz : price (T + 1) = 0)
    {s k : ℕ} (hs : s ≤ T) :
    release price h T hz s = k ↔ s < k ∧ price k ≤ threshold price h T s ∧
      ∀ i, s < i → i < k → threshold price h T s < price i := by
  have hr := release_rule price h T hz
  constructor
  · rintro rfl
    exact ⟨hr.after s hs, hr.affordable s hs, hr.waiting s hs⟩
  · rintro ⟨hsk, ha, hw⟩
    rcases lt_trichotomy (release price h T hz s) k with hlt | heq | hgt
    · exact ((hw _ (hr.after s hs) hlt).trans_le (hr.affordable s hs)).false.elim
    · exact heq
    · exact ((hr.waiting s hs k hsk hgt).trans_le ha).false.elim

theorem delay_comparison_concrete {price h : ℕ → ℝ} {T : ℕ}
    (input : BoundedInput price h T) (x : ℕ → ℝ) (u : ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ T) (hX : ∀ t ≤ T, |x t| ≤ 1) (hU : |u| ≤ 1) :
    (∑ t ∈ Icc a b, h t * (x t - u)) + (∑ k ∈ Ioc a b, price k * |x k - x (k - 1)|) ≤
      (∑ t ∈ Ico a b, gradient price h T input.terminal t * (x t - u)) +
      (∑ k ∈ Ioc a b, ((levelCount T : ℝ) + 1) * price k * |x k - x (k - 1)|) +
      4 * (levelCount T : ℝ) :=
  delay_comparison (release_rule price h T input.terminal) x u hab hb input.nonneg
    (fun _ hs ↦ slope_le_threshold input hs) (fun _ hk ↦ concrete_pending_card_le input hk)
    input.slope_le hX hU

private theorem floor_energy_le {price h : ℕ → ℝ} {T a b : ℕ}
    (input : BoundedInput price h T) (hb : b ≤ T) :
    (∑ s ∈ Ioc a b, (h s ^ 2 + price s * |h s| + floorTerm T * |h s|)) ≤
      (∑ s ∈ Ioc a b, (h s ^ 2 + price s * |h s|)) + 1 := by
  have hcard : (Ioc a b).card ≤ T + 1 := by
    rw [← card_range (T + 1)]
    apply card_le_card
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_Ioc.mp hs).2.trans hb))
  have hmass : (∑ s ∈ Ioc a b, |h s|) ≤ (T : ℝ) + 1 := by
    calc
      _ ≤ ∑ _s ∈ Ioc a b, (1 : ℝ) := by
        apply sum_le_sum
        intro s hs
        exact input.slope_le s ((mem_Ioc.mp hs).2.trans hb)
      _ ≤ _ := by simpa using (show ((Ioc a b).card : ℝ) ≤ (T : ℝ) + 1 by exact_mod_cast hcard)
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add_left
    ((mul_le_mul_of_nonneg_left hmass (floorTerm_pos T).le).trans (floorTerm_mul_le_one T)) _

/-- The batch energy bound uses only the input energy on the internal edges and one endpoint term. -/
theorem delay_internal_energy_concrete {price h : ℕ → ℝ} {T : ℕ}
    (input : BoundedInput price h T) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    {M : ℝ} (hM : 0 ≤ M) (hLocal : ∀ s ∈ Ioc a b, price s ≤ M) :
    (∑ t ∈ Ico a b, (gradient price h T input.terminal t ^ 2 +
      ((levelCount T : ℝ) + 1) * price (t + 1) * |gradient price h T input.terminal t|)) ≤
      (3 * (levelCount T : ℝ) + 2) *
        ((∑ s ∈ Ioc a b, (h s ^ 2 + price s * |h s|)) + 1) +
      2 * (levelCount T : ℝ) * ((levelCount T : ℝ) + ((levelCount T : ℝ) + 1) * M) := by
  have h := delay_internal_energy_le (release_rule price h T input.terminal) hab hb
    (floorTerm_pos T).le hM hLocal input.nonneg input.slope_le
    (fun s hs ↦ (threshold_bounds price h T s (input.nonneg s hs)).2.le)
    (fun _ hk ↦ concrete_pending_card_le input hk)
  refine h.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_left (floor_energy_le input hb) (by positivity)

end CSC2421.DelaySchedule
