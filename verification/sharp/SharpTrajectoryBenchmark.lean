import SharpTrajectoryGroups
import SharpTrajectorySigns

/-! Fresh-start lower bound from the actual clipped forward blocks. The adversary reveals
a sign only on the second half of each nonempty fragment. All rounds are zero-based. -/

namespace CSC2421.SharpTrajectoryBenchmark

open Finset CSC2421.SharpTrajectory CSC2421.SimultaneousPartition CSC2421.ScheduleMinimax
open CSC2421.SharpTrajectorySigns
noncomputable section

def lo (a : ℕ) (p : ℕ → ℝ) (r : ℕ) := max a (blockStart 1 p r)
def hi (b r : ℕ) := min b (r+1)
def reveal (a b : ℕ) (p : ℕ → ℝ) (r : ℕ) := lo a p r + (hi b r - lo a p r)/2
def weight (a b : ℕ) (p : ℕ → ℝ) (r : ℕ) := hi b r - reveal a b p r

private theorem clipped_eq (a b : ℕ) (p : ℕ → ℝ) (r : ℕ) :
    sourceBlock 1 p r ∩ Ico a b = Ico (lo a p r) (hi b r) := by
  ext t
  simp only [mem_inter, sourceBlock, mem_Icc, mem_Ico, lo, hi, max_le_iff, lt_min_iff]
  omega

theorem clipped_card (a b : ℕ) (p : ℕ → ℝ) (r : ℕ) :
    fragment a b p r = hi b r - lo a p r := by simp [fragment, clipped_eq, Nat.card_Ico]

private theorem owner_iff {T a b r t : ℕ} (hbT : b ≤ T)
    {p : ℕ → ℝ} (hr : r ∈ ends T p) :
    t ∈ Ico a b ∧ blockEnd T 1 p t = r ↔ t ∈ Ico (lo a p r) (hi b r) := by
  rw [← clipped_eq]
  constructor
  · rintro ⟨hti,he⟩
    exact mem_inter.mpr ⟨he ▸ mem_own_source ((mem_Ico.mp hti).2.trans_le hbT) p, hti⟩
  · intro ht
    obtain ⟨hs,hw⟩ := mem_inter.mp ht
    exact ⟨hw, blockEnd_of_mem_source (mem_filter.mp hr).2 hs⟩

def lossSlope (T a b : ℕ) (p : ℕ → ℝ) (s : ℕ → Bool) (t : ℕ) : ℝ :=
  let r := blockEnd T 1 p t
  if t ∈ Ico a b ∧ reveal a b p r ≤ t then sign (s r) else 0

theorem slope_bounded (T a b : ℕ) (p : ℕ → ℝ) (s : ℕ → Bool) (t : ℕ) :
    |lossSlope T a b p s t| ≤ 1 := by
  unfold lossSlope
  dsimp only
  split
  · cases s (blockEnd T 1 p t) <;> norm_num [sign]
  · norm_num

/-- No slope seen before a fragment's reveal uses that fragment's sign or a later sign. -/
theorem past_before_reveal {T a b r : ℕ} (hbT : b ≤ T) {p : ℕ → ℝ}
    (hr : r ∈ ends T p) (hweight : 0 < weight a b p r) {s v : ℕ → Bool}
    (hs : ∀ i < r, s i = v i) {t : ℕ} (ht : t < reveal a b p r) :
    lossSlope T a b p s t = lossSlope T a b p v t := by
  unfold lossSlope
  dsimp only
  split
  · rename_i h
    have hrev : reveal a b p r ∈ Ico (lo a p r) (hi b r) := by
      have h := hweight
      unfold weight at h
      exact mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
    have horev := (owner_iff hbT hr).mpr hrev
    by_cases htlo : lo a p r ≤ t
    · have ho := (owner_iff hbT hr).mpr (mem_Ico.mpr ⟨htlo, ht.trans (mem_Ico.mp hrev).2⟩)
      have hh := h.2
      rw [ho.2] at hh
      omega
    · have hstart : t < blockStart 1 p r := by
        have ha := (mem_Ico.mp h.1).1
        unfold lo at htlo
        omega
      have hown := mem_own_source ((mem_Ico.mp h.1).2.trans_le hbT) p
      have hless : blockEnd T 1 p t < r := by
        have hupper := blockEnd_le (t := t) (r := r) (G := (1:ℝ)) (price := p)
          (by have := blockStart_le 1 p r; omega) (mem_filter.mp hr).2
        apply lt_of_le_of_ne hupper
        intro heq
        rw [heq] at hown
        exact (not_le_of_gt hstart) (mem_Icc.mp hown).1
      rw [hs _ hless]
  · rfl

private theorem clipped_sum {T a b r : ℕ} (hbT : b ≤ T) {p : ℕ → ℝ}
    (hr : r ∈ ends T p) (s : ℕ → Bool) (x : ℕ → ℝ) :
    ∑ t ∈ (Ico a b).filter (fun t ↦ blockEnd T 1 p t = r), lossSlope T a b p s t * x t =
      ∑ t ∈ Ico (reveal a b p r) (hi b r), sign (s r) * x t := by
  have hset : (Ico a b).filter (fun t ↦ blockEnd T 1 p t = r) =
      Ico (lo a p r) (hi b r) := by ext t; exact mem_filter.trans (owner_iff hbT hr)
  rw [hset]
  let S := Ico (lo a p r) (hi b r)
  have he : S.filter (fun t ↦ reveal a b p r ≤ t) = Ico (reveal a b p r) (hi b r) := by
    ext t
    have h : lo a p r ≤ reveal a b p r := Nat.le_add_right _ _
    simp [S]; omega
  rw [← he, sum_filter]
  apply sum_congr rfl
  intro t ht
  have hh := (owner_iff hbT hr).mpr ht
  by_cases ha : reveal a b p r ≤ t <;> simp [lossSlope, hh.1, hh.2, ha]

/-- Internal suffix fees cover the gain from every action after its first prediction. -/
theorem suffix_freeze {T a b r : ℕ} {p : ℕ → ℝ}
    (hr : r ∈ ends T p) (s : ℕ → Bool) (x : ℕ → ℝ) :
    (weight a b p r:ℝ) * sign (s r) * x (reveal a b p r) ≤
      (∑ t ∈ Ico (reveal a b p r) (hi b r), sign (s r) * x t) +
      ∑ t ∈ Ico (reveal a b p r) (hi b r-1), p (t+1) * |x (t+1)-x t| := by
  let k := reveal a b p r
  let u := hi b r
  by_cases he : k < u
  · let n := u - k - 1
    have hn : n + 1 = u - k := by omega
    have hcover (j : ℕ) (hj : j < n) : ((n:ℝ) - j) ≤ p (k+j+1) := by
      have hlow : blockStart 1 p r ≤ k := (le_max_right _ _).trans (Nat.le_add_right _ _)
      have hbase : k+j < r := by
        have h := min_le_right b (r+1)
        change u ≤ r+1 at h
        omega
      have hnc := not_cut_inside_source (le_trans hlow (Nat.le_add_right _ _)) hbase
      have hclock : blockStart 1 p (k+j) = blockStart 1 p r := by
        have ht : k+j ∈ sourceBlock 1 p r := mem_Icc.mpr
          ⟨le_trans hlow (Nat.le_add_right _ _), hbase.le⟩
        have heq := blockEnd_of_mem_source (mem_filter.mp hr).2 ht
        have hs : ∀ i, k+j ≤ i → i ≤ r → blockStart 1 p i = blockStart 1 p (k+j) := by
          intro i hit
          induction i, hit using Nat.le_induction with
          | base => intro; rfl
          | succ i hki ih =>
            intro hir
            rw [blockStart_succ, if_neg (not_cut_inside_source
              ((mem_Icc.mp ht).1.trans hki) (by omega)), ih (by omega)]
        exact (hs r hbase.le le_rfl).symm
      have hprice := incoming_price_ge_of_not_cut hnc
      simp only [one_mul, blockLength, hclock] at hprice
      have hdo : n-j ≤ k+j+1-blockStart 1 p r := by
        dsimp [n, k, reveal, lo, hi, u] at *
        omega
      have hh : ((n-j:ℕ):ℝ) ≤ p (k+j+1) := (Nat.cast_le.mpr hdo).trans hprice
      rwa [Nat.cast_sub (by omega : j ≤ n)] at hh
    have hsg : |sign (s r)| ≤ 1 := by cases s r <;> norm_num [sign]
    have hf := signed_loss_freezing (fun i ↦ x (k+i)) (fun i ↦ p (k+i))
      (fun i ↦ |x (k+i+1) - x (k+i)|) n (G := 1) zero_le_one hsg
      (fun _ _ ↦ le_rfl) (fun j hj ↦ by simpa using hcover j hj)
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    change (↑(u-k):ℝ) * sign (s r) * x k ≤
      (∑ i ∈ range (u-k), sign (s r) * x (k+i)) +
        ∑ i ∈ range (u-1-k), p (k+i+1) * |x (k+i+1) - x (k+i)|
    have hn' : u-1-k = n := by omega
    simpa only [← hn, hn', sum_const, card_range, nsmul_eq_mul, Nat.add_zero, mul_assoc,
      Nat.add_assoc] using hf
  · have hu : u-k = 0 := by omega
    have hzero : weight a b p r = 0 := hu
    rw [hzero, Nat.cast_zero, zero_mul, zero_mul, Ico_eq_empty_of_le (show hi b r ≤ k by omega),
      Ico_eq_empty_of_le (show hi b r - 1 ≤ k by omega)]
    simp

private theorem end_maps {T a b : ℕ} (hbT : b ≤ T) (p : ℕ → ℝ) (t : ℕ)
    (ht : t ∈ Ico a b) : blockEnd T 1 p t ∈ ends T p := by
  have h := (blockEnd_spec (G := (1:ℝ)) (price := p) ((mem_Ico.mp ht).2.trans_le hbT)).2
  exact mem_filter.mpr ⟨mem_range.mpr h.1, h⟩

private theorem physical_sum {T a b : ℕ} (hbT : b ≤ T) (p : ℕ → ℝ) (s : ℕ → Bool)
    (x : ℕ → ℝ) : (∑ t ∈ Ico a b, lossSlope T a b p s t * x t) =
      ∑ r ∈ ends T p, ∑ t ∈ Ico (reveal a b p r) (hi b r), sign (s r) * x t := by
  rw [← sum_fiberwise_of_maps_to (end_maps hbT p)]
  exact sum_congr rfl fun r hr ↦ clipped_sum hbT hr s x

private theorem fee_cover {T a b : ℕ} (hbT : b ≤ T) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x : ℕ → ℝ) :
    (∑ r ∈ ends T p, ∑ t ∈ Ico (reveal a b p r) (hi b r-1), p (t+1) * |x (t+1)-x t|) ≤
      ∑ t ∈ Ico a (b-1), p (t+1) * |x (t+1)-x t| := by
  rw [← sum_fiberwise_of_maps_to (end_maps (show b-1 ≤ T by omega) p)]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ mul_nonneg (hp _) (abs_nonneg _))
  intro t ht
  obtain ⟨hk,hu⟩ := mem_Ico.mp ht
  have hlow : a ≤ reveal a b p r := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hhi : hi b r ≤ b := min_le_left _ _
  apply mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  exact ((owner_iff hbT hr).mpr (mem_Ico.mpr
    ⟨(Nat.le_add_right (lo a p r) _).trans hk, by omega⟩)).2

/-- For any predictable scalar positions there is a fixed unit-slope sequence whose
loss plus movement exceeds the best fixed endpoint in [-1/2,1/2] by the benchmark
lower bound. This applies also to a policy's expected projected positions. -/
theorem physical_lower {T a b : ℕ} (hbT : b ≤ T) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (choice : (t : ℕ) → (Fin t → ℝ) → ℝ) :
    ∃ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) ∧
      let x := fun t ↦ choice t (fun i ↦ g i.val)
      Real.sqrt (fragmentEnergy T a b p) / (4 * Real.sqrt 3) ≤
        (∑ t ∈ Ico a b, g t * x t) + (∑ t ∈ Ico a (b-1), p (t+1) * |x (t+1)-x t|) +
          |∑ t ∈ Ico a b, g t| / 2 := by
  classical
  let w := fun r ↦ if r ∈ ends T p then (weight a b p r:ℝ) else 0
  let bet := fun r (s : ℕ → Bool) ↦ if r ∈ ends T p ∧ 0 < weight a b p r then
    choice (reveal a b p r) (fun i ↦ lossSlope T a b p s i.val) else 0
  have hpast : ∀ r s v, (∀ i < r, s i = v i) → bet r s = bet r v := by
    intro r s v hs
    dsimp only [bet]
    split
    · rename_i h
      congr 1
      exact funext fun i ↦ past_before_reveal hbT h.1 h.2 hs i.isLt
    · rfl
  obtain ⟨s,hs⟩ := predictable_sign_lower w bet hpast T
  let g := lossSlope T a b p s
  let x := fun t ↦ choice t (fun i ↦ g i.val)
  refine ⟨g, slope_bounded _ _ _ _ _, ?_⟩
  let suffixW := fun r ↦ (weight a b p r:ℝ)
  have hsum (f : ℕ → ℝ) : ∑ i ∈ range T, w i * f i =
      ∑ i ∈ ends T p, suffixW i * f i := by
    rw [← sum_filter_add_sum_filter_not (range T) (fun i ↦ i ∈ ends T p)]
    have he : (range T).filter (fun i ↦ i ∈ ends T p) = ends T p := by
      ext i
      constructor
      · exact fun h ↦ (mem_filter.mp h).2
      · exact fun h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩
    rw [he]
    simp only [w, suffixW]
    have hzero : ∑ i ∈ (range T).filter (fun i ↦ i ∉ ends T p),
      (if i ∈ ends T p then (weight a b p i:ℝ) else 0) * f i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
    rw [hzero, add_zero]
    exact sum_congr rfl fun i hi ↦ by simp [hi]
  have henergy : fragmentEnergy T a b p ≤ 4 * (∑ r ∈ range T, (w r)^2) := by
    simp_rw [pow_two, hsum, mul_sum]
    apply sum_le_sum
    intro r hr
    have he := forward_suffix_square (fragment a b p r)
    rw [clipped_card] at he
    have hsub : hi b r - lo a p r - (hi b r - lo a p r)/2 = weight a b p r := by
      unfold weight reveal
      omega
    rw [hsub] at he
    simpa [suffixW,w,hr,pow_two,clipped_card] using he
  have hroot : Real.sqrt (fragmentEnergy T a b p) / (4 * Real.sqrt 3) ≤
      Real.sqrt ((∑ t ∈ range T, w t ^ 2) / 3) / 2 := by
    rw [Real.sqrt_div (sum_nonneg (fun _ _ ↦ sq_nonneg _))]
    have hh := Real.sqrt_le_sqrt henergy
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))] at hh
    norm_num at hh
    have h3 : 0 < Real.sqrt 3 := by positivity
    calc
      _ ≤ 2 * Real.sqrt (∑ t ∈ range T, w t ^ 2) / (4 * Real.sqrt 3) :=
        div_le_div_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hslope : ∑ t ∈ Ico a b, g t = ∑ r ∈ range T, w r * sign (s r) := by
    have hid := physical_sum (a := a) hbT p s (fun _ ↦ (1:ℝ))
    simpa [hsum, g, suffixW, weight, mul_comm] using hid
  have hpaid : (∑ r ∈ range T, w r * sign (s r) * bet r s) ≤
      (∑ t ∈ Ico a b, g t * x t) + ∑ t ∈ Ico a (b-1), p (t+1) * |x (t+1)-x t| := by
    simp_rw [mul_assoc, hsum]
    rw [show g = lossSlope T a b p s by rfl, physical_sum hbT p s]
    apply le_trans _ (add_le_add_left (fee_cover hbT p hp x) _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have hf := suffix_freeze (a := a) (b := b) hr s x
    by_cases h : 0 < weight a b p r
    · simpa [suffixW,bet,hr,h,x,g,mul_assoc] using hf
    · simpa [suffixW,bet,hr,h,Nat.eq_zero_of_not_pos h] using hf
  change _ ≤ (∑ t ∈ Ico a b, g t * x t) + _ + _
  rw [hslope]
  exact (hroot.trans hs).trans (add_le_add_right hpaid _)

end
end CSC2421.SharpTrajectoryBenchmark
