import SharpLowerRandomized

/-!
# Fresh-start ceilings for the scalar hard schedule

A zero-start projected learner receives each block's average supporting slope only after
the block ends. We compare with every fixed feasible scalar on the full hard prefix.
-/

namespace CSC2421.SharpLowerBenchmark

open Finset CSC2421.PriceTiming CSC2421.SharpLowerRandomized
noncomputable section

private def clip (y : ℝ) := max (-1) (min 1 y)

private theorem clip_mem (y : ℝ) : |clip y| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_dist (y u : ℝ) (hu : |u| ≤ 1) : |clip y - u| ≤ |y - u| := by
  obtain ⟨hul, huu⟩ := abs_le.mp hu
  have he : clip u = u := by simp [clip, max_eq_right hul, min_eq_right huu]
  calc
    _ = |clip y - clip u| := by rw [he]
    _ ≤ max |(-1 : ℝ) - (-1)| |min 1 y - min 1 u| := abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 y - min 1 u| := by simp
    _ ≤ max |(1 : ℝ) - 1| |y - u| := abs_min_sub_min_le_max _ _ _ _
    _ = _ := by simp

def blockSum (g : ℕ → ℝ) (m j : ℕ) : ℝ := ∑ r ∈ range m, g (j*m+r)

def blockAction (g : ℕ → ℝ) (q m : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => clip (blockAction g q m j - blockSum g m j / ((q : ℝ) * m))

def action (g : ℕ → ℝ) (q m t : ℕ) := blockAction g q m (t/m)

private theorem block_mem (g : ℕ → ℝ) (q m j : ℕ) : |blockAction g q m j| ≤ 1 := by
  cases j with
  | zero => simp [blockAction]
  | succ j => exact clip_mem _

theorem action_feasible (g : ℕ → ℝ) (q m t : ℕ) : |action g q m t| ≤ 1 :=
  block_mem _ _ _ _

private theorem block_past {g h : ℕ → ℝ} (q m j : ℕ)
    (hh : ∀ t < j*m, g t = h t) : blockAction g q m j = blockAction h q m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he : blockSum g m j = blockSum h m j := by
      apply sum_congr rfl
      intro r hr
      apply hh
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left (mem_range.mp hr) _
    rw [blockAction, blockAction, he, ih (fun t ht ↦ hh t
      (ht.trans_le (Nat.mul_le_mul_right m (Nat.le_succ j))))]

theorem action_causal (g h : ℕ → ℝ) (q m t : ℕ) (hh : ∀ s < t, g s = h s) :
    action g q m t = action h q m t :=
  block_past q m _ (fun s hs ↦ hh s (hs.trans_le (Nat.div_mul_le_self _ _)))

private theorem partition_sum (f : ℕ → ℝ) (m J : ℕ) :
    ∑ t ∈ range (J*m), f t = ∑ j ∈ range J, ∑ r ∈ range m, f (j*m+r) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem block_bound {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) (m j : ℕ) :
    |blockSum g m j| ≤ m := by
  unfold blockSum
  calc
    _ ≤ ∑ r ∈ range m, |g (j*m+r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ range m, (1:ℝ) := sum_le_sum fun i _ ↦ hg _
    _ = _ := by simp

private theorem move_bound {g : ℕ → ℝ} {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hg : ∀ t, |g t| ≤ 1) (j : ℕ) :
    |blockAction g q m (j+1) - blockAction g q m j| ≤ 1 / (q : ℝ) := by
  rw [blockAction]
  refine (clip_dist _ _ (block_mem _ _ _ _)).trans ?_
  rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by positivity : 0 < (q:ℝ)*m)]
  apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)*m)).mpr
  convert block_bound hg m j using 1
  field_simp

private theorem loss_bound {g : ℕ → ℝ} {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hg : ∀ t, |g t| ≤ 1) {u : ℝ} (hu : |u| ≤ 1) :
    ∑ t ∈ range (q^2*m), g t * (action g q m t - u) ≤ (m : ℝ)*q := by
  let x := blockAction g q m
  let B := blockSum g m
  let K : ℝ := (q : ℝ)*m
  have hK : 0 < K := by dsimp [K]; positivity
  have hr : ∀ j, 2*K*(B j * (x j - u)) ≤
      K^2*((x j-u)^2 - (x (j+1)-u)^2) + (m : ℝ)^2 := by
    intro j
    have hp := sq_le_sq.mpr (clip_dist (x j-B j/K) u hu)
    change (x (j+1)-u)^2 ≤ (x j-B j/K-u)^2 at hp
    have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg K)
    field_simp [hK.ne'] at hp
    have hsq := sq_le_sq.mpr (show |B j| ≤ |(m : ℝ)| by simpa using block_bound hg m j)
    have he : (x j-B j/K-u)^2 * K^2 = ((x j-u)*K-B j)^2 := by
      field_simp [hK.ne']; ring
    nlinarith only [hmul, he, hsq]
  have hs := sum_le_sum (s := range (q^2)) (fun j _ ↦ hr j)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_range_sub'] at hs
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow] at hs
  have hinit : (x 0-u)^2 ≤ 1 := by
    change (0-u)^2 ≤ 1
    have hu' := sq_le_sq.mpr (show |u| ≤ |(1:ℝ)| by simpa using hu)
    norm_num at hu' ⊢
    exact hu'
  have hv : K^2*((x 0-u)^2-(x (q^2)-u)^2) ≤ K^2 := by
    have hb : (x 0-u)^2-(x (q^2)-u)^2 ≤ 1 := by nlinarith only [hinit, sq_nonneg (x (q^2)-u)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (sq_nonneg K)
  have ht : (∑ j ∈ range (q^2), B j * (x j - u)) ≤ (m : ℝ)*q := by
    apply le_of_mul_le_mul_left (a := 2*K) _ (by positivity)
    dsimp [K] at hs hv ⊢
    nlinarith only [hs, hv]
  rw [partition_sum]
  convert ht using 1
  apply sum_congr rfl
  intro j _
  change _ = (∑ r ∈ range m, g (j*m+r)) * (x j - u)
  rw [sum_mul]
  apply sum_congr rfl
  intro r hr'
  have he : (j*m+r)/m = j := by rw [Nat.mul_comm j m, Nat.mul_add_div hm,
    Nat.div_eq_of_lt (mem_range.mp hr'), Nat.add_zero]
  simp only [action,he,x]

private theorem edge_bound {g : ℕ → ℝ} {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hg : ∀ t, |g t| ≤ 1) (j r : ℕ) (hr : r < m) :
    twoTierPrice m (j*m+r) * |action g q m (j*m+r) - action g q m (j*m+r-1)| ≤
      if r = 0 then (m : ℝ)/(2*q) else 0 := by
  have he : (j*m+r)/m = j := by rw [Nat.mul_comm j m, Nat.mul_add_div hm,
    Nat.div_eq_of_lt hr, Nat.add_zero]
  by_cases h0 : r=0
  · subst r
    rw [if_pos rfl, Nat.add_zero]
    cases j with
    | zero => simp [action]; positivity
    | succ j =>
      have hold : (j.succ*m-1)/m = j := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.succ_mul]; omega
        · exact Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hm) (by decide)
      simp only [twoTierPrice, Nat.mul_mod_left, if_true, action, Nat.mul_div_cancel _ hm, hold]
      calc
        _ ≤ (m : ℝ)/2 * (1/(q:ℝ)) := mul_le_mul_of_nonneg_left (move_bound hq hm hg j) (by positivity)
        _ = _ := by ring
  · have he' : j*m+r-1 = j*m+(r-1) := by omega
    have hold : (j*m+r-1)/m = j := by rw [he', Nat.mul_comm j m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
    simp [action, he, hold, h0]

/-- Full prefix: every bounded supporting gradient and every feasible comparator.
The proof uses one projected update per block and the exact two-tier movement fees. -/
theorem full_ceiling {g lossGap : ℕ → ℝ} {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hg : ∀ t, |g t| ≤ 1) {u : ℝ} (hu : |u| ≤ 1)
    (hsupport : ∀ t < q^2*m, lossGap t ≤ g t * (action g q m t - u)) :
    (∑ t ∈ range (q^2*m), lossGap t) +
      (∑ t ∈ Ioc 0 (q^2*m-1), twoTierPrice m t * |action g q m t - action g q m (t-1)|) ≤
        4 * (m : ℝ) * q := by
  have hl := (sum_le_sum (fun i hi ↦ hsupport i (mem_range.mp hi))).trans (loss_bound hq hm hg hu)
  let cost := fun t ↦ twoTierPrice m t * |action g q m t - action g q m (t-1)|
  have hset : Ioc 0 (q^2*m-1) ⊆ range (q^2*m) := by
    intro t ht
    have := mem_Ioc.mp ht
    exact mem_range.mpr (by omega)
  have hpos (t : ℕ) : 0 ≤ cost t := by
    unfold cost twoTierPrice
    split_ifs <;> positivity
  have hmov : ∑ t ∈ Ioc 0 (q^2*m-1), cost t ≤ (m : ℝ)*q/2 := by
    calc
      _ ≤ ∑ t ∈ range (q^2*m), cost t := sum_le_sum_of_subset_of_nonneg hset (fun t _ _ ↦ hpos t)
      _ = _ := partition_sum cost m (q^2)
      _ ≤ ∑ _j ∈ range (q^2), ∑ r ∈ range m, if r=0 then (m : ℝ)/(2*q) else 0 :=
        sum_le_sum fun j _ ↦ sum_le_sum fun r hr ↦ edge_bound hq hm hg j r (mem_range.mp hr)
      _ = _ := by simp [hm]; field_simp; ring
  change _ + (∑ t ∈ Ioc 0 (q^2*m-1), cost t) ≤ _
  nlinarith only [hl, hmov, show (0:ℝ) ≤ (m:ℝ)*q by positivity]

/-- Holding zero costs nothing and gives at most two units over a pair for any feasible u. -/
theorem pair_ceiling {g₁ g₂ u a b : ℝ} (h₁ : |g₁| ≤ 1) (h₂ : |g₂| ≤ 1)
    (hu : |u| ≤ 1) (ha : a ≤ g₁*(0-u)) (hb : b ≤ g₂*(0-u)) : a+b ≤ 4 := by
  have h (g : ℝ) (hg : |g| ≤ 1) : g*(0-u) ≤ 1 := calc
    _ ≤ |g*(0-u)| := le_abs_self _
    _ = |g| * |u| := by simp [abs_mul]
    _ ≤ 1*1 := mul_le_mul hg hu (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num
  linarith [h g₁ h₁, h g₂ h₂]

end
end CSC2421.SharpLowerBenchmark
