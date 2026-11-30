import LocalMovementTheorem

/-!
# Finite lower-bound kernels for simultaneous regret and sequential prices

An action function may represent expected actions. The movement function then
represents expected absolute movement, which dominates differences of expected
actions. This convention keeps the estimates independent of a probability-space
representation of the learner.
-/

namespace MovementRegret.PriceTiming

open Finset

noncomputable section

private theorem sum_Ioc_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ s ∈ Ioc a (b + 1), f s) = (∑ s ∈ Ioc a b, f s) + f (b + 1) := by
  have hset : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
    ext s
    simp only [mem_Ioc, mem_insert]
    omega
  rw [hset, sum_insert (by simp : b + 1 ∉ Ioc a b), add_comm]

/-- Absolute variation also controls a path of expected actions. -/
theorem path_bound (x d : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hd : ∀ s ∈ Ioc a b, |x s - x (s - 1)| ≤ d s) :
    |x b - x a| ≤ ∑ s ∈ Ioc a b, d s := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst a
      simp
  | succ b ih =>
      rcases hab.eq_or_lt with heq | hlt
      · subst a
        simp
      · have hab' : a ≤ b := by omega
        have hp := ih hab' (fun s hs ↦ hd s (mem_Ioc.mpr
          ⟨(mem_Ioc.mp hs).1, (mem_Ioc.mp hs).2.trans (Nat.le_succ b)⟩))
        have hs := hd (b + 1) (mem_Ioc.mpr ⟨hlt, le_rfl⟩)
        have ht : |x (b + 1) - x a| ≤ |x (b + 1) - x b| + |x b - x a| := by
          have he : x (b + 1) - x a = (x (b + 1) - x b) + (x b - x a) := by ring
          rw [he]
          exact abs_add_le _ _
        rw [sum_Ioc_succ d hab']
        simp only [Nat.add_sub_cancel] at hs
        linarith

private theorem total_variation_mono (d : ℕ → ℝ) {a s b : ℕ} (hsb : s ≤ b)
    (hd : ∀ k ∈ Ioc a b, 0 ≤ d k) :
    (∑ k ∈ Ioc a s, d k) ≤ ∑ k ∈ Ioc a b, d k := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ ↦ hd k hk)
  intro k hk
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hsb⟩

/-- Price and slope feedback available before an action determine it. -/
def NextPriceCausal (A : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ h h' price price' t, (∀ s < t, h s = h' s) → (∀ s ≤ t, price s = price' s) →
    A h price t = A h' price' t

/-- With one extra price available, the latest visible price is the outgoing edge. -/
def ExtraPriceCausal (A : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ h h' price price' t, (∀ s < t, h s = h' s) → (∀ s ≤ t + 1, price s = price' s) →
    A h price t = A h' price' t

/-- A trigger chosen using the expected action at t survives changing future feedback. -/
theorem trigger_preserved {A : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} (hA : NextPriceCausal A)
    {h h' price price' : ℕ → ℝ} {t : ℕ}
    (hh : ∀ s < t, h s = h' s) (hp : ∀ s ≤ t, price s = price' s)
    (hHit : (1 / 2 : ℝ) ≤ A h price t) :
    (1 / 2 : ℝ) ≤ A h' price' t := by
  rwa [← hA h h' price price' t hh hp]

/-- A candidate cheap block, retaining all feedback strictly before its start. -/
def cheapSlope (prior : ℕ → ℝ) (a h m : ℕ) (s : ℕ) : ℝ :=
  if s < a then prior s else if s < a + h then -1 / (m : ℝ) else 0

def cheapPrice (prior : ℕ → ℝ) (a s : ℕ) : ℝ :=
  if s < a then prior s else 0

/-- The lock starts after the trigger, which remains a cheap action. -/
def lockedSlope (prior : ℕ → ℝ) (a trigger m : ℕ) (s : ℕ) : ℝ :=
  if s < a then prior s else if s ≤ trigger then -1 / (m : ℝ)
    else if s ≤ trigger + m then 1 else 0

def lockedPrice (prior : ℕ → ℝ) (a trigger m : ℕ) (s : ℕ) : ℝ :=
  if s < a then prior s else if trigger < s ∧ s ≤ trigger + m then m else 0

theorem lock_preserves_action {A : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} (hA : NextPriceCausal A)
    (prefixSlope prefixPrice : ℕ → ℝ) {a h m trigger : ℕ}
    (ht : trigger ∈ Ico a (a + h)) :
    A (cheapSlope prefixSlope a h m) (cheapPrice prefixPrice a) trigger =
      A (lockedSlope prefixSlope a trigger m) (lockedPrice prefixPrice a trigger m) trigger := by
  apply hA
  · intro s hs
    by_cases hsa : s < a
    · simp [cheapSlope, lockedSlope, hsa]
    · simp [cheapSlope, lockedSlope, hsa, hs.le, hs.trans (mem_Ico.mp ht).2]
  · intro s hs
    by_cases hsa : s < a
    · simp [cheapPrice, lockedPrice, hsa]
    · simp [cheapPrice, lockedPrice, hsa, not_lt_of_ge hs]

theorem lock_changes_outgoing_message (prior : ℕ → ℝ) {a trigger m : ℕ}
    (ha : a ≤ trigger) (hm : 0 < m) :
    cheapPrice prior a (trigger + 1) = 0 ∧
      lockedPrice prior a trigger m (trigger + 1) = m := by
  have hl : ¬ trigger + 1 < a := by omega
  have hu : trigger + 1 ≤ trigger + m := by omega
  simp [cheapPrice, lockedPrice, hl, hu]

/-- The cheap-phase lower bound when the learner remains below the threshold. -/
theorem cheap_prefix_loss (x : ℕ → ℝ) (a h : ℕ) {m : ℝ} (hm : 0 < m)
    (hx : ∀ t ∈ Ico a (a + h), x t ≤ 1 / 2) :
    (h : ℝ) / (2 * m) ≤ ∑ t ∈ Ico a (a + h), (1 - x t) / m := by
  calc
    _ = ∑ _t ∈ Ico a (a + h), 1 / (2 * m) := by
      simp [Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      have hp : 1 / (2 * m) = (1 / 2) / m := by field_simp
      rw [hp]
      apply div_le_div_of_nonneg_right _ hm.le
      linarith [hx t ht]

/-- A lock phase with slope +1 and incoming price m preserves its initial loss. -/
theorem lock_loss (x d : ℕ → ℝ) (a m : ℕ)
    (hd : ∀ s ∈ Ioc a (a + m), |x s - x (s - 1)| ≤ d s) :
    (m : ℝ) * (1 + x a) ≤
      (∑ s ∈ Ioc a (a + m), (1 + x s)) +
        (m : ℝ) * (∑ s ∈ Ioc a (a + m), d s) := by
  let V := ∑ s ∈ Ioc a (a + m), d s
  have hd0 : ∀ s ∈ Ioc a (a + m), 0 ≤ d s := fun s hs ↦ (abs_nonneg _).trans (hd s hs)
  have hbound : ∀ s ∈ Ioc a (a + m), 1 + x a - V ≤ 1 + x s := by
    intro s hs
    obtain ⟨has, hsm⟩ := mem_Ioc.mp hs
    have hsubset : ∀ j ∈ Ioc a s, |x j - x (j - 1)| ≤ d j := by
      intro j hj
      exact hd j (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans hsm⟩)
    have hp := (path_bound x d has.le hsubset).trans (total_variation_mono d hsm hd0)
    have hp' := (neg_le_neg hp).trans (neg_abs_le (x s - x a))
    linarith
  have hsum : (∑ _s ∈ Ioc a (a + m), (1 + x a - V)) ≤ ∑ s ∈ Ioc a (a + m), (1 + x s) :=
    sum_le_sum hbound
  simp only [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul] at hsum
  change (m : ℝ) * (1 + x a) ≤ _ + (m : ℝ) * V
  linarith only [hsum]

/-- A successful lock plus all cheap credit loses at least five quarters of m. -/
theorem successful_block (x d : ℕ → ℝ) (a m : ℕ) (credit : ℝ)
    (hHit : (1 / 2 : ℝ) ≤ x a) (hCredit : -(m : ℝ) / 4 ≤ credit)
    (hd : ∀ s ∈ Ioc a (a + m), |x s - x (s - 1)| ≤ d s) :
    5 * (m : ℝ) / 4 ≤ credit +
      (∑ s ∈ Ioc a (a + m), (1 + x s)) +
        (m : ℝ) * (∑ s ∈ Ioc a (a + m), d s) := by
  have hlock := lock_loss x d a m hd
  have hh := mul_le_mul_of_nonneg_left hHit (show 0 ≤ (m : ℝ) by positivity)
  linarith only [hlock, hh, hCredit]

/-- Cheap loss can pay at most m/4 against the opposite fixed comparator. -/
theorem cheap_prefix_credit (x : ℕ → ℝ) {a k m : ℕ} (hm : 0 < m)
    (hk : 8 * (k : ℝ) ≤ (m : ℝ) ^ 2)
    (hx : ∀ t ∈ Ico a (a + k), x t ≤ 1) :
    -(m : ℝ) / 4 ≤ ∑ t ∈ Ico a (a + k), -(1 + x t) / (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (k : ℝ) * (-2 / (m : ℝ)) := by
      have he : (k : ℝ) * (-2 / (m : ℝ)) = (-2 * (k : ℝ)) / (m : ℝ) := by ring
      rw [he, le_div_iff₀ hmR]
      nlinarith only [hk]
    _ = ∑ _t ∈ Ico a (a + k), -2 / (m : ℝ) := by
      simp [Nat.card_Ico, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      exact div_le_div_of_nonneg_right (by linarith [hx t ht]) hmR.le

/-- Cheap rounds have local first-order energy at most one eighth. -/
theorem cheap_interval_energy (h price : ℕ → ℝ) {a b m : ℕ} (hm : 0 < m)
    (hc : 8 * ((b - a : ℕ) : ℝ) ≤ (m : ℝ) ^ 2)
    (hpattern : ∀ s ∈ Ioc a b, h s = -1 / (m : ℝ) ∧ price s = 0) :
    LocalMovement.energy price h a b ≤ 1 / 8 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ = ∑ _s ∈ Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2 := by
      unfold LocalMovement.energy
      apply sum_congr rfl
      intro s hs
      rw [(hpattern s hs).1, (hpattern s hs).2]
      ring
    _ ≤ _ := by
      simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
      apply (div_le_iff₀ (sq_pos_of_pos hmR)).mpr
      linarith only [hc]

/-- Conditional on any fixed prefix, either the cheap block loses or its locked continuation
loses against the opposite fixed comparator. The distance function can be expected movement. -/
theorem cheap_or_lock {A D : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} (hA : NextPriceCausal A)
    (hBound : ∀ g p t, A g p t ≤ 1)
    (hDistance : ∀ g p s, |A g p s - A g p (s - 1)| ≤ D g p s)
    (prefixSlope prefixPrice : ℕ → ℝ) {a h m : ℕ} (hm : 0 < m)
    (hLength : 8 * (h : ℝ) ≤ (m : ℝ) ^ 2) :
    (h : ℝ) / (2 * (m : ℝ)) ≤
        (∑ t ∈ Ico a (a + h),
          (1 - A (cheapSlope prefixSlope a h m) (cheapPrice prefixPrice a) t) / (m : ℝ)) ∨
      ∃ trigger ∈ Ico a (a + h),
        let g := lockedSlope prefixSlope a trigger m
        let p := lockedPrice prefixPrice a trigger m
        let x := A g p
        let d := D g p
        5 * (m : ℝ) / 4 ≤
          (∑ t ∈ Ico a (trigger + 1), -(1 + x t) / (m : ℝ)) +
            (∑ s ∈ Ioc trigger (trigger + m), (1 + x s)) +
            (m : ℝ) * (∑ s ∈ Ioc trigger (trigger + m), d s) := by
  let xCheap := A (cheapSlope prefixSlope a h m) (cheapPrice prefixPrice a)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  by_cases ha : ∀ t ∈ Ico a (a + h), xCheap t ≤ 1 / 2
  · exact Or.inl (cheap_prefix_loss xCheap a h hmR ha)
  · push_neg at ha
    obtain ⟨t, ht, hHit⟩ := ha
    right
    refine ⟨t, ht, ?_⟩
    dsimp only
    let x := A (lockedSlope prefixSlope a t m) (lockedPrice prefixPrice a t m)
    have hx : (1 / 2 : ℝ) ≤ x t :=
      hHit.le.trans_eq (lock_preserves_action hA prefixSlope prefixPrice ht)
    have hcount : t + 1 - a ≤ h := by have := mem_Ico.mp ht; omega
    have hcast : ((t + 1 - a : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hcount
    have hLen : 8 * ((t + 1 - a : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by linarith
    have hcredit := cheap_prefix_credit (a := a) (k := t + 1 - a) hm hLen
      (x := x) (fun s _ ↦ hBound _ _ s)
    have hidx : a + (t + 1 - a) = t + 1 := by have := mem_Ico.mp ht; omega
    rw [hidx] at hcredit
    exact successful_block x _ t m _ hx hcredit (fun s _ ↦ hDistance _ _ s)

/-- Consecutive block lower bounds add without losing any endpoint charges. -/
theorem sum_lower_by_blocks (f : ℕ → ℝ) (n k : ℕ) (B : ℝ)
    (hBlock : ∀ j < k, B ≤ ∑ s ∈ Ico (j * n) ((j + 1) * n), f s) :
    (k : ℝ) * B ≤ ∑ s ∈ range (k * n), f s := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp := ih (fun j hj ↦ hBlock j (hj.trans (Nat.lt_succ_self k)))
      have hl := hBlock k (Nat.lt_succ_self k)
      have he := sum_Ico_consecutive f (Nat.zero_le (k * n))
        (Nat.mul_le_mul_right n (Nat.le_succ k))
      simp only [Nat.Ico_zero_eq_range] at he
      rw [← he]
      push_cast
      linarith only [hp, hl]

/-- Consecutive blocks of size m have price m/2 at joins and m² within blocks. -/
def twoTierPrice (m s : ℕ) : ℝ :=
  if s % m = 0 then (m : ℝ) / 2 else (m : ℝ) ^ 2

private theorem join_count_le (m K : ℕ) (hm : 0 < m) :
    ((Ioc 0 (K * m - 1)).filter (fun s ↦ s % m = 0)).card ≤ K := by
  calc
    _ ≤ (range K).card := by
      apply card_le_card_of_injOn (fun s ↦ s / m)
      · intro s hs
        have he := mem_Ioc.mp (mem_filter.mp hs).1
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by omega))
      · intro s hs t ht he
        change s / m = t / m at he
        have hms := Nat.mod_add_div s m
        have hmt := Nat.mod_add_div t m
        rw [(mem_filter.mp hs).2, zero_add, he] at hms
        rw [(mem_filter.mp ht).2, zero_add] at hmt
        exact hms.symm.trans hmt
    _ = K := card_range K

private theorem edge_count_le (N : ℕ) : (Ioc 0 (N - 1)).card ≤ N := by
  simp [Nat.card_Ioc]

/-- A uniform movement charge bound for adjacent pairs constrains total motion. -/
theorem total_variation_of_pair_budgets (m K : ℕ) (hm : 0 < m) (d : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hPair : ∀ s ∈ Ioc 0 (K * m - 1), twoTierPrice m s * d s ≤ B) :
    (∑ s ∈ Ioc 0 (K * m - 1), d s) ≤ 3 * B * (K : ℝ) / (m : ℝ) := by
  let edges := Ioc 0 (K * m - 1)
  let joins := edges.filter (fun s ↦ s % m = 0)
  let within := edges.filter (fun s ↦ ¬ s % m = 0)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hj : (∑ s ∈ joins, d s) ≤ (K : ℝ) * (2 * B / m) := by
    calc
      _ ≤ ∑ _s ∈ joins, 2 * B / (m : ℝ) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨hse, hsm⟩ := mem_filter.mp hs
        have hp := hPair s hse
        rw [twoTierPrice, if_pos hsm] at hp
        apply (le_div_iff₀ hmR).mpr
        nlinarith only [hp]
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast join_count_le m K hm) (by positivity)
  have hw : (∑ s ∈ within, d s) ≤ ((K * m : ℕ) : ℝ) * (B / (m : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _s ∈ within, B / (m : ℝ) ^ 2 := by
        apply sum_le_sum
        intro s hs
        obtain ⟨hse, hsm⟩ := mem_filter.mp hs
        have hp := hPair s hse
        rw [twoTierPrice, if_neg hsm] at hp
        exact (le_div_iff₀ (sq_pos_of_pos hmR)).mpr (by simpa only [mul_comm] using hp)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        have hc : within.card ≤ K * m :=
          (card_le_card (filter_subset _ _)).trans (edge_count_le _)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hsplit : (∑ s ∈ joins, d s) + (∑ s ∈ within, d s) = ∑ s ∈ edges, d s := by
    exact sum_filter_add_sum_filter_not edges (fun s ↦ s % m = 0) d
  change (∑ s ∈ edges, d s) ≤ _
  rw [← hsplit]
  calc
    _ ≤ _ := add_le_add hj hw
    _ = _ := by
      push_cast
      field_simp [hmR.ne']
      ring

def pairScore (price gap d : ℕ → ℝ) (s : ℕ) : ℝ :=
  gap (s - 1) + gap s + price s * d s

def fullScore (price gap d : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ s ∈ range T, gap s) + ∑ s ∈ Ioc 0 (T - 1), price s * d s

theorem horizon_fifth_power (q : ℕ) : q ^ 2 * (2 * q ^ 3) = 2 * q ^ 5 := by ring

/-- A uniform factor relative to pair benchmark 4 and full benchmark at most 4mq is
at least q/12. Since the horizon is 2q⁵, this is a fifth-root lower bound. -/
theorem simultaneous_factor (q : ℕ) (hq : 2 ≤ q) (gap d : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hFirst : 1 ≤ gap 0) (hGap : ∀ t < q ^ 2 * (2 * q ^ 3), 0 ≤ gap t)
    (hDiff : ∀ s ∈ Ioc 0 (q ^ 2 * (2 * q ^ 3) - 1), |gap s - gap (s - 1)| ≤ d s)
    (hPair : ∀ s ∈ Ioc 0 (q ^ 2 * (2 * q ^ 3) - 1),
      pairScore (twoTierPrice (2 * q ^ 3)) gap d s ≤ 4 * ρ)
    (hFull : fullScore (twoTierPrice (2 * q ^ 3)) gap d (q ^ 2 * (2 * q ^ 3)) ≤
      4 * ((2 * q ^ 3 : ℕ) : ℝ) * (q : ℝ) * ρ) :
    (q : ℝ) / 12 ≤ ρ := by
  let m := 2 * q ^ 3
  let K := q ^ 2
  let T := K * m
  let edges := Ioc 0 (T - 1)
  have hq0 : 0 < q := by omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hT : 0 < T := by dsimp [T, K]; positivity
  have hKR : (K : ℝ) = (q : ℝ) ^ 2 := by simp [K]
  have hmEq : (m : ℝ) = 2 * (q : ℝ) ^ 3 := by simp [m]
  by_contra! hSmall
  have hd0 : ∀ s ∈ edges, 0 ≤ d s := fun s hs ↦ (abs_nonneg _).trans (hDiff s hs)
  have hp : ∀ s ∈ edges, twoTierPrice m s * d s ≤ 4 * ρ := by
    intro s hs
    have hs' := mem_Ioc.mp hs
    have h1 := hGap s (by change s < T; omega)
    have h2 := hGap (s - 1) (by change s - 1 < T; omega)
    have ht := hPair s hs
    change gap (s - 1) + gap s + twoTierPrice m s * d s ≤ 4 * ρ at ht
    linarith only [h1, h2, ht]
  have hscaled : 3 * (4 * ρ) * (K : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hmR).mpr
    rw [hKR, hmEq]
    have hh := mul_le_mul_of_nonneg_right hSmall.le (sq_nonneg (q : ℝ))
    nlinarith only [hh]
  have hMove : (∑ s ∈ edges, d s) ≤ 1 / 2 :=
    (total_variation_of_pair_budgets m K hm d (by positivity) hp).trans hscaled
  have hHalf : ∀ t ∈ range T, (1 / 2 : ℝ) ≤ gap t := by
    intro t ht
    have ht' : t ≤ T - 1 := by have := mem_range.mp ht; omega
    have hlocal : ∀ s ∈ Ioc 0 t, |gap s - gap (s - 1)| ≤ d s := by
      intro s hs
      exact hDiff s (mem_Ioc.mpr ⟨(mem_Ioc.mp hs).1, (mem_Ioc.mp hs).2.trans ht'⟩)
    have hpath := (path_bound gap d (Nat.zero_le t) hlocal).trans
      ((total_variation_mono d ht' hd0).trans hMove)
    have hpath' := (neg_le_neg hpath).trans (neg_abs_le (gap t - gap 0))
    linarith only [hFirst, hpath']
  have hLower : (T : ℝ) / 2 ≤ fullScore (twoTierPrice m) gap d T := by
    have hdiag := sum_le_sum (f := fun _ ↦ (1 / 2 : ℝ)) hHalf
    simp only [sum_const, card_range, nsmul_eq_mul] at hdiag
    have hmovement : 0 ≤ ∑ s ∈ edges, twoTierPrice m s * d s := by
      apply sum_nonneg
      intro s hs
      have hpr : 0 ≤ twoTierPrice m s := by unfold twoTierPrice; split_ifs <;> positivity
      exact mul_nonneg hpr (hd0 s hs)
    unfold fullScore
    change _ ≤ (∑ s ∈ range T, gap s) + ∑ s ∈ edges, twoTierPrice m s * d s
    linarith only [hdiag, hmovement]
  have hUpper : fullScore (twoTierPrice m) gap d T ≤ 4 * (m : ℝ) * (q : ℝ) * ρ := hFull
  have hTR : (T : ℝ) = (K : ℝ) * (m : ℝ) := by simp [T]
  have hlt := mul_lt_mul_of_pos_left hSmall
    (show 0 < 4 * (m : ℝ) * (q : ℝ) by positivity)
  have hpos : 0 < (m : ℝ) * (q : ℝ) ^ 2 := by positivity
  rw [hTR, hKR] at hLower
  linarith only [hLower, hUpper, hlt, hpos]

/-- Actual actions follow the shadow except when the incoming edge exceeds the cutoff. -/
def clippedAction (price y : ℕ → ℝ) (C : ℝ) : ℕ → ℝ
  | 0 => y 0
  | t + 1 => if price (t + 1) ≤ C then y (t + 1) else clippedAction price y C t

theorem clipping_preserves_extra_price_causality
    {A : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ} (hA : ExtraPriceCausal A) (C : ℝ) :
    ExtraPriceCausal (fun h price ↦ clippedAction price (A h (fun s ↦ min (price s) C)) C) := by
  intro h h' price price' t
  induction t with
  | zero =>
      intro hh hp
      apply hA _ _ _ _ 0 hh
      intro s hs
      rw [hp s hs]
  | succ t ih =>
      intro hh hp
      have hcurrent := hp (t + 1) (by omega)
      simp only [clippedAction, hcurrent]
      split_ifs
      · apply hA _ _ _ _ (t + 1) hh
        intro s hs
        rw [hp s hs]
      · exact ih (fun s hs ↦ hh s (by omega)) (fun s hs ↦ hp s (by omega))

theorem clippedAction_eq_of_cheap {price y : ℕ → ℝ} {C : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : price s ≤ C) : clippedAction price y C s = y s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  simp [clippedAction, hp]

theorem clippedAction_stays_feasible {price y : ℕ → ℝ} (C : ℝ) (hy : ∀ t, |y t| ≤ 1) :
    ∀ t, |clippedAction price y C t| ≤ 1 := by
  intro t
  induction t with
  | zero => exact hy 0
  | succ t ih =>
      rw [clippedAction]
      split_ifs
      · exact hy (t + 1)
      · exact ih

private theorem abs_gap_triangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact abs_add_le _ _

/-- The clipped shadow pays both actual movement and the residual gap potential. -/
theorem clipped_shadow_movement (price y : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ s, 0 ≤ price s) {a b : ℕ} (hab : a ≤ b) :
    (∑ s ∈ Ioc a b, price s * |clippedAction price y C s - clippedAction price y C (s - 1)|) +
        C * |clippedAction price y C b - y b| ≤
      (∑ s ∈ Ioc a b, min (price s) C * |y s - y (s - 1)|) +
        C * |clippedAction price y C a - y a| := by
  let x := clippedAction price y C
  induction b with
  | zero =>
      have h : a = 0 := by omega
      subst a
      simp
  | succ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · have hab' : a ≤ b := by omega
        have hprev := ih hab'
        change (∑ s ∈ Ioc a (b + 1), price s * |x s - x (s - 1)|) +
          C * |x (b + 1) - y (b + 1)| ≤
            (∑ s ∈ Ioc a (b + 1), min (price s) C * |y s - y (s - 1)|) +
              C * |x a - y a|
        rw [sum_Ioc_succ _ hab', sum_Ioc_succ _ hab']
        simp only [Nat.add_sub_cancel]
        have hstep :
            price (b + 1) * |x (b + 1) - x b| + C * |x (b + 1) - y (b + 1)| ≤
              min (price (b + 1)) C * |y (b + 1) - y b| + C * |x b - y b| := by
          by_cases hcheap : price (b + 1) ≤ C
          · have hsync : x (b + 1) = y (b + 1) :=
              clippedAction_eq_of_cheap (Nat.succ_pos b) hcheap
            rw [hsync, sub_self, abs_zero, mul_zero, add_zero, min_eq_left hcheap]
            have htriangle := mul_le_mul_of_nonneg_left
              (abs_gap_triangle (y (b + 1)) (y b) (x b)) (hp (b + 1))
            rw [abs_sub_comm (y b) (x b), mul_add] at htriangle
            exact htriangle.trans (add_le_add_left
              (mul_le_mul_of_nonneg_right hcheap (abs_nonneg _)) _)
          · have hfreeze : x (b + 1) = x b := by
              change clippedAction price y C (b + 1) = clippedAction price y C b
              rw [clippedAction, if_neg hcheap]
            rw [hfreeze, sub_self, abs_zero, mul_zero, zero_add, min_eq_right (le_of_not_ge hcheap)]
            have htriangle := mul_le_mul_of_nonneg_left
              (abs_gap_triangle (x b) (y b) (y (b + 1))) hC
            rw [abs_sub_comm (y b) (y (b + 1)), mul_add] at htriangle
            linarith only [htriangle]
        change (∑ s ∈ Ioc a b, price s * |x s - x (s - 1)|) + C * |x b - y b| ≤
          (∑ s ∈ Ioc a b, min (price s) C * |y s - y (s - 1)|) +
            C * |x a - y a| at hprev
        linarith only [hprev, hstep]

theorem clipped_total_movement (price y : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ s, 0 ≤ price s) (b : ℕ) :
    (∑ s ∈ Ioc 0 b, price s * |clippedAction price y C s - clippedAction price y C (s - 1)|) ≤
      ∑ s ∈ Ioc 0 b, min (price s) C * |y s - y (s - 1)| := by
  have he := clipped_shadow_movement price y hC hp (Nat.zero_le b)
  simp only [clippedAction, sub_self, abs_zero, mul_zero, add_zero] at he
  exact (le_add_of_nonneg_right (mul_nonneg hC (abs_nonneg _))).trans he

/-- On a cheap interval the only discrepancy is the first action and its outgoing edge. -/
theorem clipped_low_interval_cost (price h y : ℕ → ℝ) {C : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hp : ∀ s, 0 ≤ price s) (hy : ∀ s, |y s| ≤ 1) (hh : ∀ s, |h s| ≤ 1)
    (hCheap : ∀ s ∈ Ioc a b, price s ≤ C) (u : ℝ) :
    LocalMovement.cost price h (clippedAction price y C) a b u ≤
      LocalMovement.cost (fun s ↦ min (price s) C) h y a b u +
        2 + 2 * LocalMovement.localMax price a b := by
  let x := clippedAction price y C
  let M := LocalMovement.localMax price a b
  have hx := clippedAction_stays_feasible (price := price) C hy
  have hsync : ∀ s ∈ Ioc a b, x s = y s := fun s hs ↦
    clippedAction_eq_of_cheap ((Nat.zero_le a).trans_lt (mem_Ioc.mp hs).1) (hCheap s hs)
  have hgap : |x a - y a| ≤ 2 := (abs_sub _ _).trans (by linarith [hx a, hy a])
  have hlin : (∑ s ∈ Icc a b, h s * (x s - u)) ≤
      (∑ s ∈ Icc a b, h s * (y s - u)) + 2 := by
    calc
      _ ≤ ∑ s ∈ Icc a b, (h s * (y s - u) + if s = a then 2 else 0) := by
        apply sum_le_sum
        intro s hs
        by_cases hea : s = a
        · subst s
          rw [if_pos rfl]
          have he : h a * (x a - u) - h a * (y a - u) = h a * (x a - y a) := by ring
          have habs : |h a * (x a - y a)| ≤ 2 := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (hh a) (abs_nonneg _)).trans (by simpa using hgap)
          have hh' := (le_abs_self (h a * (x a - y a))).trans habs
          linarith only [he, hh']
        · rw [if_neg hea, add_zero, hsync s (mem_Ioc.mpr
            ⟨lt_of_le_of_ne (mem_Icc.mp hs).1 (Ne.symm hea), (mem_Icc.mp hs).2⟩)]
      _ = _ := by rw [sum_add_distrib]; simp [hab]
  have hmove : (∑ s ∈ Ioc a b, price s * |x s - x (s - 1)|) ≤
      (∑ s ∈ Ioc a b, min (price s) C * |y s - y (s - 1)|) + 2 * M := by
    calc
      _ ≤ ∑ s ∈ Ioc a b, (min (price s) C * |y s - y (s - 1)| +
          if s = a + 1 then 2 * M else 0) := by
        apply sum_le_sum
        intro s hs
        rw [hsync s hs, min_eq_left (hCheap s hs)]
        by_cases he : s = a + 1
        · subst s
          rw [if_pos rfl, Nat.add_sub_cancel]
          have htriangle := abs_gap_triangle (y (a + 1)) (y a) (x a)
          rw [abs_sub_comm (y a) (x a)] at htriangle
          have hmul := mul_le_mul_of_nonneg_left (htriangle.trans (add_le_add_left hgap _))
            (hp (a + 1))
          have hm : price (a + 1) ≤ M := LocalMovement.le_localMax price hs
          linarith only [hmul, mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2)]
        · rw [if_neg he, add_zero]
          have hin : s - 1 ∈ Ioc a b := by
            obtain ⟨hl, hu⟩ := mem_Ioc.mp hs
            exact mem_Ioc.mpr (by omega)
          rw [hsync (s - 1) hin]
      _ ≤ _ := by
        rw [sum_add_distrib]
        by_cases he : a + 1 ∈ Ioc a b
        · simp [he]
        · have hzero : 0 ≤ 2 * M :=
            mul_nonneg (by norm_num) (LocalMovement.localMax_nonneg price a b)
          simpa [he] using (le_add_of_nonneg_right hzero :
            (∑ s ∈ Ioc a b, min (price s) C * |y s - y (s - 1)|) ≤
              (∑ s ∈ Ioc a b, min (price s) C * |y s - y (s - 1)|) + 2 * M)
  unfold LocalMovement.cost
  change (∑ s ∈ Icc a b, h s * (x s - u)) + (∑ s ∈ Ioc a b, price s * |x s - x (s - 1)|) ≤ _
  linarith only [hlin, hmove]

end

end MovementRegret.PriceTiming
