import LocalMovementTheorem

/-!
# Contraction of high-price transitions

The block clock advances exactly across edges at or below the cutoff. The
compressed learner receives the true slope on singleton blocks and zero on
other blocks. The original action stays fixed on each block.
-/

namespace MovementRegret.PriceContraction

open Finset
open LocalMovement

noncomputable section

/-- The zero-based rank of the block that contains the round. -/
def rank (price : ℕ → ℝ) (K : ℝ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => rank price K t + if price (t + 1) ≤ K then 1 else 0

def Boundary (price : ℕ → ℝ) (K : ℝ) (s : ℕ) : Prop :=
  0 < s ∧ price s ≤ K

theorem rank_mono (price : ℕ → ℝ) (K : ℝ) : Monotone (rank price K) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [rank]
  omega

theorem rank_le (price : ℕ → ℝ) (K : ℝ) (t : ℕ) : rank price K t ≤ t := by
  induction t with
  | zero => simp [rank]
  | succ t ih => rw [rank]; split_ifs <;> omega

theorem rank_jump {price : ℕ → ℝ} {K : ℝ} {s : ℕ} (hs : Boundary price K s) :
    rank price K s = rank price K (s - 1) + 1 := by
  obtain ⟨hs, hp⟩ := hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  simp [rank, hp]

theorem rank_freeze {price : ℕ → ℝ} {K : ℝ} {s : ℕ} (hs : 0 < s) (hp : K < price s) :
    rank price K s = rank price K (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  simp [rank, not_le_of_gt hp]

theorem boundary_rank_inj {price : ℕ → ℝ} {K : ℝ} {s t : ℕ}
    (hs : Boundary price K s) (ht : Boundary price K t)
    (he : rank price K s = rank price K t) : s = t := by
  rcases lt_trichotomy s t with hst | heq | hts
  · have hm := rank_mono price K (show s ≤ t - 1 by omega)
    have hj := rank_jump ht
    omega
  · exact heq
  · have hm := rank_mono price K (show t ≤ s - 1 by omega)
    have hj := rank_jump hs
    omega

theorem boundary_rank_exists {price : ℕ → ℝ} {K : ℝ} {a b j : ℕ}
    (haj : rank price K a < j) (hjb : j ≤ rank price K b) :
    ∃ s ∈ Ioc a b, Boundary price K s ∧ rank price K s = j := by
  induction b with
  | zero => simp [rank] at hjb; omega
  | succ b ih =>
    by_cases hj : j ≤ rank price K b
    · obtain ⟨s, hs, hkeep, hr⟩ := ih hj
      exact ⟨s, mem_Ioc.mpr ⟨(mem_Ioc.mp hs).1, (mem_Ioc.mp hs).2.trans (Nat.le_succ _)⟩,
        hkeep, hr⟩
    · have hab : a < b + 1 := by
        by_contra! hn
        have hm := rank_mono price K hn
        omega
      by_cases hp : price (b + 1) ≤ K
      · have hkeep : Boundary price K (b + 1) := ⟨Nat.succ_pos _, hp⟩
        have hr := rank_jump hkeep
        simp only [Nat.add_sub_cancel] at hr
        exact ⟨b + 1, mem_Ioc.mpr ⟨hab, le_rfl⟩, hkeep, by omega⟩
      · simp [rank, hp] at hjb
        exact (hj hjb).elim

/-- Rounds whose block contains no other original round in the horizon. -/
def Singleton (price : ℕ → ℝ) (K : ℝ) (T s : ℕ) : Prop :=
  ∀ t ≤ T, rank price K t = rank price K s → t = s

def singletonRounds (price : ℕ → ℝ) (K : ℝ) (T : ℕ) : Finset ℕ := by
  classical
  exact (range (T + 1)).filter (Singleton price K T)

theorem mem_singletonRounds {price : ℕ → ℝ} {K : ℝ} {T s : ℕ} :
    s ∈ singletonRounds price K T ↔ s ≤ T ∧ Singleton price K T s := by
  classical
  simp [singletonRounds, Nat.lt_succ_iff]

private theorem singleton_boundary {price : ℕ → ℝ} {K : ℝ} {T s : ℕ}
    (hs : s ≤ T) (hp : 0 < s) (hS : Singleton price K T s) : Boundary price K s := by
  refine ⟨hp, ?_⟩
  by_contra! hg
  have he := hS (s - 1) (by omega) (rank_freeze hp hg).symm
  omega

def boundaryFiber (price : ℕ → ℝ) (K : ℝ) (T j : ℕ) : Finset ℕ := by
  classical
  exact (range (T + 1)).filter (fun s ↦ Boundary price K s ∧ rank price K s = j)

theorem mem_boundaryFiber {price : ℕ → ℝ} {K : ℝ} {T j s : ℕ} :
    s ∈ boundaryFiber price K T j ↔ s ≤ T ∧ Boundary price K s ∧ rank price K s = j := by
  classical
  simp [boundaryFiber, Nat.lt_succ_iff]

def slopeFiber (price : ℕ → ℝ) (K : ℝ) (T j : ℕ) : Finset ℕ :=
  (singletonRounds price K T).filter (fun s ↦ rank price K s = j)

theorem mem_slopeFiber {price : ℕ → ℝ} {K : ℝ} {T j s : ℕ} :
    s ∈ slopeFiber price K T j ↔ s ≤ T ∧ Singleton price K T s ∧ rank price K s = j := by
  simp only [slopeFiber, mem_filter, mem_singletonRounds, and_assoc]

def compressedPrice (price : ℕ → ℝ) (K : ℝ) (T j : ℕ) : ℝ :=
  ∑ s ∈ boundaryFiber price K T j, price s

def compressedSlope (price h : ℕ → ℝ) (K : ℝ) (T j : ℕ) : ℝ :=
  ∑ s ∈ slopeFiber price K T j, h s

private theorem boundaryFiber_eq_singleton {price : ℕ → ℝ} {K : ℝ} {T j s : ℕ}
    (hs : s ∈ boundaryFiber price K T j) : boundaryFiber price K T j = {s} := by
  ext t
  simp only [mem_singleton]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ hs⟩
  obtain ⟨_, hbs, hrs⟩ := mem_boundaryFiber.mp hs
  obtain ⟨_, hbt, hrt⟩ := mem_boundaryFiber.mp ht
  exact boundary_rank_inj hbt hbs (hrt.trans hrs.symm)

private theorem slopeFiber_eq_singleton {price : ℕ → ℝ} {K : ℝ} {T j s : ℕ}
    (hs : s ∈ slopeFiber price K T j) : slopeFiber price K T j = {s} := by
  ext t
  simp only [mem_singleton]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ hs⟩
  obtain ⟨_, hsingle, hrs⟩ := mem_slopeFiber.mp hs
  obtain ⟨htt, _, hrt⟩ := mem_slopeFiber.mp ht
  exact hsingle t htt (hrt.trans hrs.symm)

theorem compressedPrice_eq {price : ℕ → ℝ} {K : ℝ} {T s : ℕ}
    (hs : s ≤ T) (hB : Boundary price K s) :
    compressedPrice price K T (rank price K s) = price s := by
  simp [compressedPrice, boundaryFiber_eq_singleton (mem_boundaryFiber.mpr ⟨hs, hB, rfl⟩)]

theorem compressedPrice_nonneg {price : ℕ → ℝ} {K : ℝ} {T : ℕ}
    (hp : ∀ s ≤ T, 0 ≤ price s) (j : ℕ) : 0 ≤ compressedPrice price K T j :=
  sum_nonneg (fun s hs ↦ hp s (mem_boundaryFiber.mp hs).1)

theorem compressedPrice_le {price : ℕ → ℝ} {K : ℝ} {T : ℕ} (hK : 0 ≤ K) (j : ℕ) :
    compressedPrice price K T j ≤ K := by
  rcases (boundaryFiber price K T j).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · simpa [compressedPrice, he] using hK
  · simpa [compressedPrice, boundaryFiber_eq_singleton hs] using (mem_boundaryFiber.mp hs).2.1.2

theorem compressedPrice_zero (price : ℕ → ℝ) (K : ℝ) (T : ℕ) :
    compressedPrice price K T 0 = 0 := by
  have hEmpty : boundaryFiber price K T 0 = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro s hs
    obtain ⟨_, hB, hr⟩ := mem_boundaryFiber.mp hs
    have hj := rank_jump hB
    omega
  simp [compressedPrice, hEmpty]

theorem compressedPrice_after_horizon (price : ℕ → ℝ) (K : ℝ) (T : ℕ) :
    compressedPrice price K T (T + 1) = 0 := by
  have hEmpty : boundaryFiber price K T (T + 1) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro s hs
    have ⟨hT, _, hr⟩ := mem_boundaryFiber.mp hs
    have hle := rank_le price K s
    omega
  simp [compressedPrice, hEmpty]

theorem compressedSlope_bound {price h : ℕ → ℝ} {K : ℝ} {T : ℕ}
    (hh : ∀ s ≤ T, |h s| ≤ 1) (j : ℕ) : |compressedSlope price h K T j| ≤ 1 := by
  rcases (slopeFiber price K T j).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · simp [compressedSlope, he]
  · simpa [compressedSlope, slopeFiber_eq_singleton hs] using hh s (mem_slopeFiber.mp hs).1

theorem compressedSlope_eq {price h : ℕ → ℝ} {K : ℝ} {T s : ℕ}
    (hs : s ≤ T) (hS : Singleton price K T s) :
    compressedSlope price h K T (rank price K s) = h s := by
  simp [compressedSlope, slopeFiber_eq_singleton (mem_slopeFiber.mpr ⟨hs, hS, rfl⟩)]

theorem compressedSlope_eq_zero_of_not_singleton {price h : ℕ → ℝ} {K : ℝ} {T s : ℕ}
    (hs : s ≤ T) (hS : ¬ Singleton price K T s) :
    compressedSlope price h K T (rank price K s) = 0 := by
  have hEmpty : slopeFiber price K T (rank price K s) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨_, htS, hr⟩ := mem_slopeFiber.mp ht
    have he := htS s hs hr.symm
    subst t
    exact hS htS
  simp [compressedSlope, hEmpty]

/-- Lift each compressed prediction to every original round in its block. -/
def lift (price : ℕ → ℝ) (K : ℝ) (T : ℕ) (A : Policy) : Policy :=
  fun h t ↦ A (compressedSlope price h K T) (rank price K t)

theorem lift_causal (price : ℕ → ℝ) (K : ℝ) (T : ℕ) {A : Policy} (hA : Causal A) :
    Causal (lift price K T A) := by
  intro h h' t agree
  apply hA
  intro j hj
  apply sum_congr rfl
  intro s hs
  have hsr := (mem_slopeFiber.mp hs).2.2
  apply agree
  by_contra! ht
  have hmono := rank_mono price K ht
  omega

/-- Every motion that is charged in the original interval occurs at one retained edge. -/
theorem movement_eq {price : ℕ → ℝ} {K : ℝ} {T a b : ℕ}
    (hb : b ≤ T) (y : ℕ → ℝ) :
    (∑ s ∈ Ioc a b, price s *
      |y (rank price K s) - y (rank price K (s - 1))|) =
    ∑ j ∈ Ioc (rank price K a) (rank price K b), compressedPrice price K T j *
      |y j - y (j - 1)| := by
  classical
  have hsum : (∑ s ∈ Ioc a b, price s * |y (rank price K s) - y (rank price K (s - 1))|) =
      ∑ s ∈ (Ioc a b).filter (Boundary price K), price s *
        |y (rank price K s) - y (rank price K (s - 1))| := by
    symm
    apply sum_subset (filter_subset _ _)
    intro s hs hn
    have hpos : 0 < s := (Nat.zero_le a).trans_lt (mem_Ioc.mp hs).1
    have hp : K < price s := lt_of_not_ge (fun hp ↦ hn (mem_filter.mpr ⟨hs, hpos, hp⟩))
    rw [rank_freeze hpos hp, sub_self, abs_zero, mul_zero]
  rw [hsum]
  apply sum_bij (fun s _ ↦ rank price K s)
  · intro s hs
    obtain ⟨hs, hB⟩ := mem_filter.mp hs
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hs
    have hl := rank_mono price K (show a ≤ s - 1 by omega)
    have hr := rank_jump hB
    exact mem_Ioc.mpr ⟨by omega, rank_mono price K hb⟩
  · intro s hs t ht he
    exact boundary_rank_inj (mem_filter.mp hs).2 (mem_filter.mp ht).2 he
  · intro j hj
    obtain ⟨s, hs, hB, he⟩ := boundary_rank_exists (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
    exact ⟨s, mem_filter.mpr ⟨hs, hB⟩, he⟩
  · intro s hs
    obtain ⟨hs, hB⟩ := mem_filter.mp hs
    rw [compressedPrice_eq ((mem_Ioc.mp hs).2.trans hb) hB]
    have hprev : rank price K s - 1 = rank price K (s - 1) := by
      have hj := rank_jump hB
      omega
    rw [hprev]

private theorem singleton_between {price : ℕ → ℝ} {K : ℝ} {T a b s : ℕ}
    (hb : b ≤ T) (hs : Singleton price K T s)
    (hr : rank price K s ∈ Icc (rank price K a) (rank price K b))
    (ha : a ≤ T) : s ∈ Icc a b := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hr
  apply mem_Icc.mpr
  constructor
  · by_contra! hlt
    have he := le_antisymm (rank_mono price K hlt.le) hl
    have hh := hs a ha he.symm
    omega
  · by_contra! hlt
    have he := le_antisymm (rank_mono price K hlt.le) hu
    have hh := hs b hb he
    omega

private theorem compressed_linear_eq {price h : ℕ → ℝ} {K : ℝ} {T a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ T) (y : ℕ → ℝ) (u : ℝ) :
    (∑ j ∈ Icc (rank price K a) (rank price K b), compressedSlope price h K T j * (y j - u)) =
    ∑ s ∈ (Icc a b) ∩ singletonRounds price K T, h s * (y (rank price K s) - u) := by
  classical
  calc
    _ = ∑ j ∈ Icc (rank price K a) (rank price K b),
        ∑ s ∈ slopeFiber price K T j, h s * (y (rank price K s) - u) := by
      apply sum_congr rfl
      intro j hj
      rw [compressedSlope, sum_mul]
      apply sum_congr rfl
      intro s hs
      rw [(mem_slopeFiber.mp hs).2.2]
    _ = ∑ s ∈ (singletonRounds price K T).filter
        (fun s ↦ rank price K s ∈ Icc (rank price K a) (rank price K b)),
        h s * (y (rank price K s) - u) := sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      apply sum_congr _ (fun _ _ ↦ rfl)
      ext s
      simp only [mem_filter, mem_inter, mem_singletonRounds]
      constructor
      · rintro ⟨⟨hT, hS⟩, hr⟩
        exact ⟨singleton_between hb hS hr (hab.trans hb), hT, hS⟩
      · rintro ⟨hs, hT, hS⟩
        obtain ⟨hsa, hsb⟩ := mem_Icc.mp hs
        exact ⟨⟨hT, hS⟩, mem_Icc.mpr ⟨rank_mono price K hsa, rank_mono price K hsb⟩⟩

private theorem interior_singleton {price : ℕ → ℝ} {K : ℝ} {T a b s : ℕ}
    (hCap : ∀ t ∈ Ioc a b, price t ≤ K) (has : a < s) (hsb : s < b) :
    Singleton price K T s := by
  intro t _ he
  have hl := rank_jump (show Boundary price K s from
    ⟨(Nat.zero_le a).trans_lt has, hCap s (mem_Ioc.mpr ⟨has, hsb.le⟩)⟩)
  have hr := rank_jump (show Boundary price K (s + 1) from
    ⟨Nat.succ_pos _, hCap (s + 1) (mem_Ioc.mpr ⟨by omega, by omega⟩)⟩)
  simp only [Nat.add_sub_cancel] at hr
  rcases lt_trichotomy t s with hts | hts | hst
  · have hm := rank_mono price K (show t ≤ s - 1 by omega)
    omega
  · exact hts
  · have hm := rank_mono price K (show s + 1 ≤ t by omega)
    omega

private theorem abs_score_le_two {h x u : ℝ} (hh : |h| ≤ 1) (hx : |x| ≤ 1) (hu : |u| ≤ 1) :
    |h * (x - u)| ≤ 2 := by
  rw [abs_mul]
  have hxu : |x - u| ≤ 2 := (abs_sub x u).trans (by linarith)
  calc
    _ ≤ 1 * |x - u| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ ≤ 2 := by simpa using hxu

/-- A low-price interval loses at most its two endpoint scores in compression. -/
theorem cost_le_compressed {price h : ℕ → ℝ} {K : ℝ} {T a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ T) (y : ℕ → ℝ) {u : ℝ}
    (hCap : ∀ s ∈ Ioc a b, price s ≤ K)
    (hh : ∀ s ≤ T, |h s| ≤ 1) (hy : ∀ j ≤ T, |y j| ≤ 1) (hu : |u| ≤ 1) :
    cost price h (fun s ↦ y (rank price K s)) a b u ≤
      cost (compressedPrice price K T) (compressedSlope price h K T) y
        (rank price K a) (rank price K b) u + 4 := by
  classical
  let retained := (Icc a b) ∩ singletonRounds price K T
  let omitted := Icc a b \ retained
  let f := fun s ↦ h s * (y (rank price K s) - u)
  have hsplit : (∑ s ∈ omitted, f s) + (∑ s ∈ retained, f s) = ∑ s ∈ Icc a b, f s :=
    sum_sdiff inter_subset_left
  have hcard : omitted.card ≤ 2 := by
    calc
      _ ≤ ({a, b} : Finset ℕ).card := by
        apply card_le_card
        intro s hs
        obtain ⟨hs', hn⟩ := mem_sdiff.mp hs
        obtain ⟨hsa, hsb⟩ := mem_Icc.mp hs'
        simp only [mem_insert, mem_singleton]
        by_contra! ho
        have hSingle := interior_singleton (T := T) hCap (show a < s by omega) (show s < b by omega)
        exact hn (mem_inter.mpr ⟨hs', mem_singletonRounds.mpr ⟨hsb.trans hb, hSingle⟩⟩)
      _ ≤ _ := (card_insert_le _ _).trans (by simp)
  have hOmitted : ∑ s ∈ omitted, f s ≤ 4 := by
    calc
      _ ≤ ∑ _s ∈ omitted, (2 : ℝ) := by
        apply sum_le_sum
        intro s hs
        have hst := (mem_Icc.mp (mem_sdiff.mp hs).1).2.trans hb
        exact (le_abs_self _).trans (abs_score_le_two (hh s hst)
          (hy _ ((rank_le price K s).trans hst)) hu)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        norm_num at *
        have hc : (omitted.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        linarith
  unfold cost
  change (∑ s ∈ Icc a b, f s) + _ ≤ _ + _
  rw [movement_eq hb, compressed_linear_eq hab hb, ← hsplit]
  linarith

theorem compressed_localMax_le {price : ℕ → ℝ} {K : ℝ} {T a b : ℕ} (hb : b ≤ T) :
    localMax (compressedPrice price K T) (rank price K a) (rank price K b) ≤ localMax price a b := by
  apply localMax_le _ (localMax_nonneg price a b)
  intro j hj
  obtain ⟨s, hs, hB, he⟩ := boundary_rank_exists (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
  rw [← he, compressedPrice_eq ((mem_Ioc.mp hs).2.trans hb) hB]
  exact le_localMax price hs

/-- Every nonzero compressed internal energy term is an original internal term. -/
theorem compressed_energy_le {price h : ℕ → ℝ} {K : ℝ} {T a b : ℕ}
    (hb : b ≤ T) (hp : ∀ s ≤ T, 0 ≤ price s) :
    energy (compressedPrice price K T) (compressedSlope price h K T)
      (rank price K a) (rank price K b) ≤ energy price h a b := by
  classical
  let J := Ioc (rank price K a) (rank price K b)
  let scores := fun s ↦ h s ^ 2 + price s * |h s|
  have hsubset : (singletonRounds price K T).filter (fun s ↦ rank price K s ∈ J) ⊆ Ioc a b := by
    intro s hs
    obtain ⟨hs, hr⟩ := mem_filter.mp hs
    obtain ⟨_, hS⟩ := mem_singletonRounds.mp hs
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hr
    apply mem_Ioc.mpr
    constructor
    · by_contra! hsa
      exact (not_lt_of_ge (rank_mono price K hsa)) hl
    · by_contra! hsb
      have he := le_antisymm (rank_mono price K hsb.le) hu
      have hh := hS b hb he
      omega
  calc
    _ = ∑ j ∈ J, ∑ s ∈ slopeFiber price K T j, scores s := by
      unfold energy
      apply sum_congr rfl
      intro j hj
      rcases (slopeFiber price K T j).eq_empty_or_nonempty with he | ⟨s, hs⟩
      · simp [compressedSlope, he]
      · have he := slopeFiber_eq_singleton hs
        obtain ⟨hst, hS, hrs⟩ := mem_slopeFiber.mp hs
        have hjp := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
        have hrle := rank_le price K s
        have hsp : 0 < s := by omega
        have hB := singleton_boundary hst hsp hS
        have hps : compressedPrice price K T j = price s := by
          rw [← hrs, compressedPrice_eq hst hB]
        simp [compressedSlope, he, hps, scores]
    _ = ∑ s ∈ (singletonRounds price K T).filter (fun s ↦ rank price K s ∈ J), scores s :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro s hs _
      dsimp [scores]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (hp s ((mem_Ioc.mp hs).2.trans hb)) (abs_nonneg _))

private theorem abs_linear_le {h x : ℕ → ℝ} {T a b : ℕ} (hb : b ≤ T)
    (hh : ∀ s ≤ T, |h s| ≤ 1) (hx : ∀ s ≤ T, |x s| ≤ 1) {u : ℝ} (hu : |u| ≤ 1) :
    |∑ s ∈ Icc a b, h s * (x s - u)| ≤ 2 * ((T : ℝ) + 1) := by
  have hcard : (Icc a b).card ≤ T + 1 := by
    rw [← card_range (T + 1)]
    apply card_le_card
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_Icc.mp hs).2.trans hb))
  calc
    _ ≤ ∑ s ∈ Icc a b, |h s * (x s - u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ Icc a b, (2 : ℝ) := by
      apply sum_le_sum
      intro s hs
      have hst := (mem_Icc.mp hs).2.trans hb
      exact abs_score_le_two (hh s hst) (hx s hst) hu
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hc : ((Icc a b).card : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hcard
      linarith

private theorem sqrt_energy_le {price h : ℕ → ℝ} {T a b : ℕ} (hb : b ≤ T)
    (hn : ∀ s ≤ T, 0 ≤ price s) (hp : ∀ s ≤ T, price s ≤ (T : ℝ) + 1)
    (hh : ∀ s ≤ T, |h s| ≤ 1) :
    Real.sqrt (energy price h a b) ≤ (T : ℝ) + 2 := by
  have hcard : (Ioc a b).card ≤ T + 1 := by
    rw [← card_range (T + 1)]
    apply card_le_card
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_Ioc.mp hs).2.trans hb))
  have henergy : energy price h a b ≤ ((T : ℝ) + 2) ^ 2 := by
    unfold energy
    calc
      _ ≤ ∑ _s ∈ Ioc a b, ((T : ℝ) + 2) := by
        apply sum_le_sum
        intro s hs
        have hst := (mem_Ioc.mp hs).2.trans hb
        have hslope := hh s hst
        have hm : price s * |h s| ≤ (T : ℝ) + 1 := by
          calc
            _ ≤ price s * 1 := mul_le_mul_of_nonneg_left hslope (hn s hst)
            _ ≤ _ := by simpa using hp s hst
        have hsq : h s ^ 2 ≤ 1 := by
          rw [← sq_abs (h s)]
          simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hslope
        linarith
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        have hc : ((Ioc a b).card : ℝ) ≤ (T : ℝ) + 2 := by
          have hb' : ((Ioc a b).card : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hcard
          linarith
        calc
          _ ≤ ((T : ℝ) + 2) * ((T : ℝ) + 2) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring
  exact (Real.sqrt_le_sqrt henergy).trans_eq (Real.sqrt_sq (by positivity))

private theorem square_ge {L : ℝ} (hL : 1 ≤ L) : L ≤ L ^ 2 := by
  nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) (show 0 ≤ L by linarith)]

private theorem one_le_budget {L C : ℝ} (hL : 1 ≤ L) (hC : 1 ≤ C) : 1 ≤ C * L ^ 2 := by
  calc
    1 ≤ L ^ 2 := hL.trans (square_ge hL)
    _ = 1 * L ^ 2 := by rw [one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (sq_nonneg _)

private theorem global_budget {P L C : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hC : 1 ≤ C) :
    C * (L ^ 2 * (1 + P) + L * (P + 1)) + 4 * P ≤ 8 * C * L ^ 2 * P := by
  have hPC : 0 ≤ P + 1 := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hp : P + 1 ≤ 2 * P := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hp (sq_nonneg L)
  have haux := mul_le_mul_of_nonneg_right (square_ge hL) hPC
  have hmain : L ^ 2 * (1 + P) + L * (P + 1) ≤ 4 * L ^ 2 * P := by
    linarith only [hscaled, haux]
  have hmainC := mul_le_mul_of_nonneg_left hmain hC0
  have hlinear := mul_le_mul_of_nonneg_right (one_le_budget hL hC)
    (show 0 ≤ 4 * P by linarith)
  linarith only [hmainC, hlinear]

/-- A learner with a price cap of T + 1 suffices for arbitrary known finite prices.
The lifted policy uses one compressed run and is causal at every original round. -/
theorem localGuarantee_of_capped {price : ℕ → ℝ} {T : ℕ} {L C : ℝ}
    (hPrice : ∀ s ≤ T, 0 ≤ price s) (hL : 1 ≤ L) (hC : 1 ≤ C)
    {A : Policy}
    (hA : LocalGuarantee A (compressedPrice price ((T : ℝ) + 1) T) T L C) :
    LocalGuarantee (lift price ((T : ℝ) + 1) T A) price T L (8 * C) := by
  let K : ℝ := (T : ℝ) + 1
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) T]
  have hK0 : 0 ≤ K := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨lift_causal price K T hA.1, ?_⟩
  intro h hh
  let p := compressedPrice price K T
  let g := compressedSlope price h K T
  let y := A g
  let x := fun s ↦ y (rank price K s)
  have hg : ∀ j ≤ T, |g j| ≤ 1 := fun j _ ↦ compressedSlope_bound hh j
  obtain ⟨hy, hAlg⟩ := hA.2 g hg
  have hx : ∀ s ≤ T, |x s| ≤ 1 := fun s hs ↦ hy _ ((rank_le price K s).trans hs)
  refine ⟨hx, ?_⟩
  intro a b hab hb u hu
  let M := localMax price a b
  let V := energy price h a b
  let B := L ^ 2 * (1 + M) + L * Real.sqrt V
  have hM : 0 ≤ M := localMax_nonneg price a b
  have hB : 1 ≤ B := by
    have hLs : 1 ≤ L ^ 2 := hL.trans (square_ge hL)
    dsimp [B]
    nlinarith only [hLs, mul_nonneg (sq_nonneg L) hM,
      mul_nonneg hL0 (Real.sqrt_nonneg V)]
  change cost price h x a b u ≤ (8 * C) * B
  by_cases hMt : M ≤ K
  · have hCap : ∀ s ∈ Ioc a b, price s ≤ K := fun _ hs ↦ (le_localMax price hs).trans hMt
    have hcost := cost_le_compressed hab hb y hCap hh hy hu
    have hc := hAlg (rank price K a) (rank price K b) (rank_mono price K hab)
      ((rank_le price K b).trans hb) u hu
    have hm : localMax p (rank price K a) (rank price K b) ≤ M :=
      compressed_localMax_le hb
    have hv : energy p g (rank price K a) (rank price K b) ≤ V :=
      compressed_energy_le hb hPrice
    have hcmp : L ^ 2 * (1 + localMax p (rank price K a) (rank price K b)) +
        L * Real.sqrt (energy p g (rank price K a) (rank price K b)) ≤ B :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hm 1) (sq_nonneg L))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hL0)
    have hcapped : cost p g y (rank price K a) (rank price K b) u ≤ C * B :=
      hc.trans (mul_le_mul_of_nonneg_left hcmp hC0)
    have hcost' : cost price h x a b u ≤ C * B + 4 :=
      hcost.trans (add_le_add_right hcapped 4)
    have hCB : 1 ≤ C * B := by
      calc
        _ ≤ B := hB
        _ = 1 * B := by rw [one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hC (by linarith)
    linarith only [hcost', hCB]
  · have hKM : K ≤ M := (lt_of_not_ge hMt).le
    let b' := rank price K T
    have hb' : b' ≤ T := rank_le price K T
    have hcostAll := hAlg 0 b' (Nat.zero_le _) hb' 0 (by norm_num)
    have hMaxAll : localMax p 0 b' ≤ K :=
      localMax_le p hK0 (fun j _ ↦ compressedPrice_le hK0 j)
    have hEnergyAll : Real.sqrt (energy p g 0 b') ≤ K + 1 := by
      have he := sqrt_energy_le (a := 0) hb' (fun j _ ↦ compressedPrice_nonneg hPrice j)
        (fun j _ ↦ compressedPrice_le hK0 j) hg
      dsimp [K]
      linarith only [he]
    have hCompressedAll : cost p g y 0 b' 0 ≤ C * (L ^ 2 * (1 + K) + L * (K + 1)) :=
      hcostAll.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hMaxAll 1) (sq_nonneg L))
          (mul_le_mul_of_nonneg_left hEnergyAll hL0)) hC0)
    have hLinearAll : -(2 * K) ≤ ∑ j ∈ Icc 0 b', g j * (y j - 0) := by
      have hlinear := abs_linear_le (a := 0) hb' hg hy (show |(0 : ℝ)| ≤ 1 by norm_num)
      exact (neg_le_neg hlinear).trans (neg_abs_le _)
    have hMovementAll : (∑ s ∈ Ioc 0 T, price s * |x s - x (s - 1)|) ≤
        C * (L ^ 2 * (1 + K) + L * (K + 1)) + 2 * K := by
      change (∑ s ∈ Ioc 0 T, price s * |y (rank price K s) - y (rank price K (s - 1))|) ≤ _
      rw [movement_eq (T := T) le_rfl, show rank price K 0 = 0 from rfl]
      unfold cost at hCompressedAll
      change (∑ j ∈ Ioc 0 b', p j * |y j - y (j - 1)|) ≤ _
      linarith only [hCompressedAll, hLinearAll]
    have hsubset : Ioc a b ⊆ Ioc 0 T := by
      intro s hs
      exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hs).1, (mem_Ioc.mp hs).2.trans hb⟩
    have hMovement : (∑ s ∈ Ioc a b, price s * |x s - x (s - 1)|) ≤
        C * (L ^ 2 * (1 + K) + L * (K + 1)) + 2 * K :=
      (sum_le_sum_of_subset_of_nonneg hsubset (fun s hs _ ↦
        mul_nonneg (hPrice s (mem_Ioc.mp hs).2) (abs_nonneg _))).trans hMovementAll
    have hLinear : (∑ s ∈ Icc a b, h s * (x s - u)) ≤ 2 * K :=
      (le_abs_self _).trans (abs_linear_le hb hh hx hu)
    have htotal : cost price h x a b u ≤ C * (L ^ 2 * (1 + K) + L * (K + 1)) + 4 * K := by
      unfold cost
      linarith only [hMovement, hLinear]
    have hKB : L ^ 2 * K ≤ B := by
      have haux := mul_le_mul_of_nonneg_left hKM (sq_nonneg L)
      dsimp [B]
      nlinarith only [haux, sq_nonneg L, mul_nonneg hL0 (Real.sqrt_nonneg V)]
    calc
      _ ≤ _ := htotal
      _ ≤ 8 * C * L ^ 2 * K := global_budget hK hL hC
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left hKB (show 0 ≤ 8 * C by positivity)
        simpa only [mul_assoc] using hp

/-- The reduction applies uniformly to any construction for quadratically capped prices. -/
theorem exists_localGuarantee_of_capped {price : ℕ → ℝ} {T : ℕ} {L C : ℝ}
    (hPrice : ∀ s ≤ T, 0 ≤ price s) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hCapped : ∀ p : ℕ → ℝ, (∀ s ≤ T, 0 ≤ p s) →
      (∀ s ≤ T, p s ≤ ((T : ℝ) + 1) ^ 2) → p (T + 1) = 0 →
      ∃ A : Policy, LocalGuarantee A p T L C) :
    ∃ A : Policy, LocalGuarantee A price T L (8 * C) := by
  let K : ℝ := (T : ℝ) + 1
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) T]
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨A, hA⟩ := hCapped (compressedPrice price K T)
    (fun s _ ↦ compressedPrice_nonneg hPrice s)
    (fun s _ ↦ (compressedPrice_le hK0 s).trans (square_ge hK))
    (compressedPrice_after_horizon price K T)
  exact ⟨lift price K T A, localGuarantee_of_capped hPrice hL hC hA⟩

end

end MovementRegret.PriceContraction
