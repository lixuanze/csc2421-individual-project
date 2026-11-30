import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Grouping the streams in the MovementRegret interval-regret proof

This file checks the schedule geometry, movement identity, comparator projection, and
aggregation. The per-stream guarantees are theorem hypotheses, corresponding to Jacobsen
et al., Theorem 4.2.
-/

open scoped BigOperators

namespace MovementRegret

/-- Movement coefficient for the transition into round `s`. -/
def movementWeight (memory : ℕ → ℕ) (T s : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc s T, (memory t - (t - s))

/-- An edge internal to a declared memory window has positive weight. -/
theorem internalWindowEdge_pos (memory : ℕ → ℕ) {T s t : ℕ}
    (hst : s ≤ t) (htT : t ≤ T) (hstart : t - memory t < s) :
    0 < movementWeight memory T s := by
  have hterm : 0 < memory t - (t - s) := by omega
  exact hterm.trans_le
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (memory j - (j - s)))
      (Finset.mem_Icc.mpr ⟨hst, htT⟩))

/-- Component number after counting the selected cuts. -/
def component (cut : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if cut (n + 1) then component cut n + 1 else component cut n

/-- Both endpoints of a retained transition are routed to one group. -/
theorem route_eq_of_noCut {κ : Type*} (group : ℕ → κ) (cut : ℕ → Bool) {n : ℕ}
    (h : cut (n + 1) = false) :
    group (component cut n) = group (component cut (n + 1)) := by
  simp [component, h]

section PathProjection

variable {α : Type*}

/-- Weighted motion after an optional immediately preceding round. -/
def motionFrom (weight : α → ℝ) (dist : α → α → ℝ) (previous : Option α) :
    List α → ℝ
  | [] => 0
  | x :: xs =>
      (previous.elim 0 (fun p ↦ weight x * dist p x)) +
        motionFrom weight dist (some x) xs

/-- Every positive or negative nonzero edge charge stays in one stream. -/
def respectsGroups {κ : Type*} (route : α → κ) (weight : α → ℝ)
    (previous : Option α) : List α → Prop
  | [] => True
  | x :: xs =>
      previous.elim True (fun p ↦ weight x = 0 ∨ route p = route x) ∧
        respectsGroups route weight (some x) xs

/-- Unweighted path from a prescribed point. -/
def pathFrom (dist : α → α → ℝ) (start : α) : List α → ℝ
  | [] => 0
  | x :: xs => dist start x + pathFrom dist x xs

/-- Path length using internal moves only. -/
def path (dist : α → α → ℝ) : List α → ℝ
  | [] => 0
  | x :: xs => pathFrom dist x xs

private lemma pathFrom_via (dist : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ dist x y) (ht : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (x y : α) (xs : List α) :
    pathFrom dist x xs ≤ dist x y + pathFrom dist y xs := by
  cases xs with
  | nil => simpa [pathFrom] using hn x y
  | cons z zs =>
    simpa [pathFrom, add_assoc] using add_le_add_right (ht x y z) (pathFrom dist z zs)

private lemma pathFrom_mono (dist : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ dist x y) (ht : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {xs ys : List α} (hsub : xs.Sublist ys) (x : α) :
    pathFrom dist x xs ≤ pathFrom dist x ys := by
  induction hsub generalizing x with
  | slnil => exact le_rfl
  | cons a _ ih => exact (ih x).trans (pathFrom_via dist hn ht x a _)
  | cons₂ a _ ih => exact add_le_add_left (ih a) _

private lemma path_le_pathFrom (dist : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ dist x y) (x : α) (xs : List α) :
    path dist xs ≤ pathFrom dist x xs := by
  cases xs with
  | nil => exact le_rfl
  | cons a as =>
    simp only [path, pathFrom]
    linarith [hn x a]

/-- Keeping a subsequence can only decrease the comparator's path length. -/
theorem path_mono_sublist (dist : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ dist x y) (ht : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {xs ys : List α} (hsub : xs.Sublist ys) : path dist xs ≤ path dist ys := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (path_le_pathFrom dist hn a _)
  | cons₂ a hsub _ => exact pathFrom_mono dist hn ht hsub a

variable {κ : Type*} [DecidableEq κ]

private def priorAgrees (route : α → κ) (k : κ) (p q : Option α) : Prop :=
  match p with
  | none => q = none
  | some y => route y = k → q = some y

private lemma filteredMotionFrom_eq (route : α → κ) (weight : α → ℝ)
    (dist : α → α → ℝ) (k : κ) (xs : List α) (p q : Option α)
    (hprev : priorAgrees route k p q) (hedge : respectsGroups route weight p xs) :
    motionFrom weight dist q (xs.filter fun x ↦ route x == k) =
      motionFrom (fun x ↦ if route x = k then weight x else 0) dist p xs := by
  induction xs generalizing p q with
  | nil => simp [motionFrom]
  | cons x xs ih =>
    simp only [respectsGroups] at hedge
    by_cases hx : route x = k
    · have hnext : priorAgrees route k (some x) (some x) := fun _ ↦ rfl
      have hrec := ih (some x) (some x) hnext hedge.2
      have hedgeEq : q.elim 0 (fun y ↦ weight x * dist y x) =
          p.elim 0 (fun y ↦ weight x * dist y x) := by
        cases p with
        | none =>
          have hq : q = none := hprev
          simp [hq]
        | some y =>
          by_cases hy : route y = k
          · have hq : q = some y := hprev hy
            simp [hq]
          · have hw : weight x = 0 :=
              hedge.1.resolve_right (fun h ↦ hy (h.trans hx))
            cases q <;> simp [hw]
      simp [List.filter_cons, hx, motionFrom, hedgeEq, hrec]
    · have hnext : priorAgrees route k (some x) q :=
        fun h ↦ (hx h).elim
      have hrec := ih (some x) q hnext hedge.2
      simpa [List.filter_cons, hx, motionFrom, Option.elim] using
        (show motionFrom weight dist q (List.filter (fun y ↦ route y == k) xs) =
            (p.elim 0 (fun _ ↦ (0 : ℝ))) +
              motionFrom (fun y ↦ if route y = k then weight y else 0) dist (some x) xs by
          cases p <;> simpa using hrec)

/-- The filtered stream charges exactly the original internal edges assigned to its group. -/
theorem filteredMotion_eq (route : α → κ) (weight : α → ℝ) (dist : α → α → ℝ)
    (k : κ) (xs : List α) (h : respectsGroups route weight none xs) :
    motionFrom weight dist none (xs.filter fun x ↦ route x == k) =
      motionFrom (fun x ↦ if route x = k then weight x else 0) dist none xs :=
  filteredMotionFrom_eq route weight dist k xs none none rfl h

variable [Fintype κ]

private lemma sum_maskedMotion (route : α → κ) (weight : α → ℝ) (dist : α → α → ℝ)
    (p : Option α) (xs : List α) :
    ∑ k, motionFrom (fun x ↦ if route x = k then weight x else 0) dist p xs =
      motionFrom weight dist p xs := by
  induction xs generalizing p with
  | nil => simp [motionFrom]
  | cons x xs ih =>
    simp only [motionFrom, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    cases p <;> simp [ite_mul]

/-- Compression and regrouping preserve the entire learner movement cost on an interval. -/
theorem sum_streamMotion_eq (route : α → κ) (weight : α → ℝ) (dist : α → α → ℝ)
    (xs : List α) (h : respectsGroups route weight none xs) :
    ∑ k, motionFrom weight dist none (xs.filter fun x ↦ route x == k) =
      motionFrom weight dist none xs := by
  simp_rw [filteredMotion_eq _ _ _ _ _ h]
  exact sum_maskedMotion route weight dist none xs

/-- The linear losses and variances sum unchanged across the streams. -/
theorem sum_streamRoundValues_eq (route : α → κ) (value : α → ℝ) (xs : List α) :
    ∑ k, (((xs.filter fun x ↦ route x == k).map value).sum) = (xs.map value).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hstep (k : κ) :
        (((x :: xs).filter fun y ↦ route y == k).map value).sum =
          (if route x = k then value x else 0) +
            (((xs.filter fun y ↦ route y == k).map value).sum) := by
      by_cases h : route x = k <;> simp [List.filter_cons, h]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp

end PathProjection

/-- Filtering the full stream preserves an original interval as a contiguous stream interval. -/
theorem filtered_interval_isInfix {α : Type*} (keep : α → Bool) (pre interval post : List α) :
    (interval.filter keep).IsInfix ((pre ++ interval ++ post).filter keep) := by
  exact ⟨pre.filter keep, post.filter keep, by simp [List.filter_append]⟩

private lemma rangeRespectsGroups {κ : Type*} (route : ℕ → κ) (weight : ℕ → ℝ)
    (h : ∀ k, weight (k + 1) = 0 ∨ route k = route (k + 1)) (a n : ℕ) :
    respectsGroups route weight (some a) (List.range' (a + 1) n) := by
  induction n generalizing a with
  | zero => simp [respectsGroups]
  | succ n ih =>
    rw [List.range'_succ]
    exact ⟨h a, ih (a + 1)⟩

/-- With any fixed set of cuts, the compressed streams preserve the retained movement. -/
theorem routedIntervalMotion_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (group : ℕ → κ) (cut : ℕ → Bool) (weight : ℕ → ℝ) (dist : ℕ → ℕ → ℝ)
    (a n : ℕ) :
    let route (t : ℕ) := group (component cut t)
    let retained (t : ℕ) := if cut t then 0 else weight t
    let interval := List.range' a n
    ∑ k, motionFrom retained dist none (interval.filter fun t ↦ route t == k) =
      motionFrom retained dist none interval := by
  dsimp only
  apply sum_streamMotion_eq
  cases n with
  | zero => simp [respectsGroups]
  | succ n =>
    rw [List.range'_succ]
    refine ⟨trivial, rangeRespectsGroups _ _ ?_ a n⟩
    intro k
    cases hk : cut (k + 1) with
    | false => exact Or.inr (route_eq_of_noCut group cut hk)
    | true => exact Or.inl (by simp [hk])

/-- Rounding a positive ceiling up to a dyadic value increases it by at most a factor of two. -/
theorem dyadic_rounding {c : ℕ} (hc : 0 < c) :
    c ≤ 2 ^ Nat.clog 2 c ∧ 2 ^ Nat.clog 2 c ≤ 2 * c := by
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) c, ?_⟩
  by_cases hone : c ≤ 1
  · have heq : c = 1 := by omega
    subst c
    simp [Nat.clog_of_right_le_one]
  · have hc' : 1 < c := by omega
    have hpow := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hc'
    have hpred : (Nat.clog 2 c).pred + 1 = Nat.clog 2 c :=
      Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hc')
    calc
      2 ^ Nat.clog 2 c = 2 ^ (Nat.clog 2 c).pred * 2 := by
        conv_lhs => rw [← hpred, pow_succ]
      _ ≤ 2 * c := by omega

/-- Sum of distinct powers of two whose largest value is at most twice the local ceiling. -/
theorem dyadic_total_le (levels : Finset ℕ) (highest ceiling : ℕ)
    (hlevels : ∀ j ∈ levels, j ≤ highest) (hceil : 2 ^ highest ≤ 2 * ceiling) :
    ∑ j ∈ levels, 2 ^ j ≤ 4 * ceiling := by
  have hsubset : levels ⊆ Finset.range (highest + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hlevels j hj))
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, 2 ^ j) + 1 = 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun j _ _ ↦ Nat.zero_le (2 ^ j))
  have htotal := hsum (highest + 1)
  rw [pow_succ] at htotal
  omega

/-- Summing the per-stream guarantees needs only the total ceiling and total variance. -/
theorem aggregate_stream_guarantees {κ : Type*} (groups : Finset κ)
    (cost pathLength ceiling energy : κ → ℝ) {D P H G C : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hpath : ∀ j ∈ groups, 0 ≤ pathLength j ∧ pathLength j ≤ P)
    (hceil : ∀ j ∈ groups, 0 ≤ ceiling j) (henergy : ∀ j, 0 ≤ energy j)
    (hceilTotal : ∑ j ∈ groups, ceiling j ≤ C)
    (hlocal : ∀ j ∈ groups, cost j ≤ (D + pathLength j) * (H + G * ceiling j) +
      Real.sqrt (D ^ 2 + D * pathLength j) * Real.sqrt (energy j)) :
    ∑ j ∈ groups, cost j ≤ (D + P) * ((groups.card : ℝ) * H + G * C) +
      Real.sqrt (D ^ 2 + D * P) *
        (Real.sqrt (groups.card : ℝ) * Real.sqrt (∑ j ∈ groups, energy j)) := by
  have hsqrt :
      ∑ j ∈ groups, Real.sqrt (energy j) ≤
        Real.sqrt (groups.card : ℝ) * Real.sqrt (∑ j ∈ groups, energy j) := by
    simpa using Real.sum_sqrt_mul_sqrt_le (f := fun _ : κ ↦ 1) (g := energy)
      groups (fun _ ↦ zero_le_one) henergy
  calc
    ∑ j ∈ groups, cost j ≤
        ∑ j ∈ groups, ((D + P) * (H + G * ceiling j) +
          Real.sqrt (D ^ 2 + D * P) * Real.sqrt (energy j)) := by
      refine Finset.sum_le_sum fun j hj ↦ (hlocal j hj).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (add_le_add_left (hpath j hj).2 D) (by
          have := hceil j hj
          positivity)
      · exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (add_le_add_left
            (mul_le_mul_of_nonneg_left (hpath j hj).2 hD) _)) (Real.sqrt_nonneg _)
    _ = (D + P) * ((groups.card : ℝ) * H + G * ∑ j ∈ groups, ceiling j) +
          Real.sqrt (D ^ 2 + D * P) * ∑ j ∈ groups, Real.sqrt (energy j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left hceilTotal hG) _) (by positivity))
        (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))

private def lossEdgeMass (I : Finset ℕ) (t m : ℕ) : ℕ :=
  ∑ s ∈ I, (if s ≤ t then m - (t - s) else 0)

private lemma lossEdgeMass_le_sq (I : Finset ℕ) (t m : ℕ) (hlegal : m ≤ t) :
    lossEdgeMass I t m ≤ m ^ 2 := by
  let W := Finset.Icc (t - m + 1) t
  calc
    lossEdgeMass I t m ≤ ∑ s ∈ I, (if s ∈ W then m else 0) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases hs : s ≤ t
      · by_cases hw : s ∈ W
        · simp [hs, hw]
        · have htz : m - (t - s) = 0 := by
            simp only [W, Finset.mem_Icc, hs, and_true, not_le] at hw
            omega
          simp [hs, hw, htz]
      · simp [hs]
    _ = (I.filter fun s ↦ s ∈ W).card * m := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ W.card * m := by
      apply Nat.mul_le_mul_right
      exact Finset.card_le_card (fun s hs ↦ (Finset.mem_filter.mp hs).2)
    _ = m ^ 2 := by
      have hcard : W.card = m := by
        simp only [W, Nat.card_Icc]
        omega
      rw [hcard, pow_two]

private lemma lossEdgeMass_zero (a b t B : ℕ) {m : ℕ} (hm : m ≤ B)
    (hout : t < a ∨ b + B < t) : lossEdgeMass (Finset.Icc a b) t m = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  have ⟨has, hsb⟩ := Finset.mem_Icc.mp hs
  by_cases hst : s ≤ t
  · rw [if_pos hst]
    rcases hout with h | h <;> omega
  · rw [if_neg hst]

private lemma movementWeight_reindex (memory : ℕ → ℕ) (T s : ℕ) :
    movementWeight memory T s =
      ∑ t ∈ Finset.Icc 0 T, (if s ≤ t then memory t - (t - s) else 0) := by
  rw [movementWeight, ← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_Icc, Finset.mem_filter, Nat.zero_le, true_and]
  exact and_comm

/-- At most `B` loss rounds charge a given edge, each by at most `B`. -/
theorem movementWeight_le_sq (memory : ℕ → ℕ) (T s B : ℕ) (hB : ∀ t, memory t ≤ B) :
    movementWeight memory T s ≤ B ^ 2 := by
  let window := Finset.Ico s (s + B)
  calc
    movementWeight memory T s ≤ ∑ t ∈ Finset.Icc s T, (if t ∈ window then B else 0) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hst := (Finset.mem_Icc.mp ht).1
      by_cases hw : t ∈ window
      · simpa [hw] using (Nat.sub_le (memory t) (t - s)).trans (hB t)
      · have htz : memory t - (t - s) = 0 := by
          simp only [window, Finset.mem_Ico, hst, true_and, not_lt] at hw
          have := hB t
          omega
        simp [hw, htz]
    _ = ((Finset.Icc s T).filter fun t ↦ t ∈ window).card * B := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ window.card * B := Nat.mul_le_mul_right _
      (Finset.card_le_card (fun _ ht ↦ (Finset.mem_filter.mp ht).2))
    _ = B ^ 2 := by simp [window, Nat.card_Ico, pow_two]

/-- Count loss rounds to bound total movement weight on an interval by clipped memory. -/
theorem intervalWeight_le_clipped (memory : ℕ → ℕ) (T a b B : ℕ) (hab : a ≤ b)
    (hlegal : ∀ t, memory t ≤ t) (hB : ∀ t, memory t ≤ B) :
    ∑ s ∈ Finset.Icc a b, movementWeight memory T s ≤
      (∑ t ∈ Finset.Icc a b, (min (memory t) (t - a)) ^ 2) + 2 * B ^ 3 := by
  let I := Finset.Icc a b
  let L := Finset.Icc a (b + B)
  let right := Finset.Icc (b + 1) (b + B)
  let early := Finset.Icc a (a + B - 1)
  have hsum :
      ∑ s ∈ I, movementWeight memory T s =
        ∑ t ∈ Finset.Icc 0 T, lossEdgeMass I t (memory t) := by
    simp_rw [movementWeight_reindex]
    exact Finset.sum_comm
  have hrestrict :
      ∑ t ∈ Finset.Icc 0 T, lossEdgeMass I t (memory t) ≤
        ∑ t ∈ L, lossEdgeMass I t (memory t) := by
    calc
      _ = ∑ t ∈ (Finset.Icc 0 T ∩ L), lossEdgeMass I t (memory t) := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun t _ hout ↦ ?_
        have hout' : t ∉ L := fun ht ↦ hout (Finset.mem_inter.mpr ⟨by assumption, ht⟩)
        have hcases : t < a ∨ b + B < t := by
          simp only [L, Finset.mem_Icc, not_and_or, not_le] at hout'
          exact hout'
        exact lossEdgeMass_zero a b t B (hB t) hcases
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ ↦ Nat.zero_le _)
  have hsplit : I ∪ right = L := by
    ext t
    simp only [I, right, L, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint I right := by
    refine Finset.disjoint_left.mpr fun t ht hr ↦ ?_
    have := (Finset.mem_Icc.mp ht).2
    have := (Finset.mem_Icc.mp hr).1
    omega
  have hright : ∑ t ∈ right, lossEdgeMass I t (memory t) ≤ B ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ right, B ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ (lossEdgeMass_le_sq _ _ _ (hlegal t)).trans
          (Nat.pow_le_pow_left (hB t) 2)
      _ = B ^ 3 := by
        have hcard : right.card = B := by
          simp only [right, Nat.card_Icc]
          omega
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        change B * B ^ 2 = B ^ 3
        ring
  have hearly : ∑ t ∈ I, (if t < a + B then B ^ 2 else 0) ≤ B ^ 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (I.filter fun t ↦ t < a + B).card ≤ B := by
      by_cases hzero : B = 0
      · have hempty : I.filter (fun t ↦ t < a + B) = ∅ := by
          ext t
          simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.not_mem_empty, iff_false,
            hzero, add_zero]
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hsub : (I.filter fun t ↦ t < a + B) ⊆ early := by
          intro t ht
          obtain ⟨htI, hlt⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp htI).1, by omega⟩
        have hcount : early.card = B := by
          simp only [early, Nat.card_Icc]
          omega
        exact (Finset.card_le_card hsub).trans_eq hcount
    calc
      _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hcard
      _ = B ^ 3 := by ring
  have hleft :
      ∑ t ∈ I, lossEdgeMass I t (memory t) ≤
        (∑ t ∈ I, (min (memory t) (t - a)) ^ 2) + B ^ 3 := by
    calc
      _ ≤ ∑ t ∈ I, ((min (memory t) (t - a)) ^ 2 + if t < a + B then B ^ 2 else 0) := by
        refine Finset.sum_le_sum fun t _ ↦ (lossEdgeMass_le_sq _ _ _ (hlegal t)).trans ?_
        by_cases ht : t < a + B
        · rw [if_pos ht]
          have := Nat.pow_le_pow_left (hB t) 2
          omega
        · have hm : memory t ≤ t - a := by have := hB t; omega
          simp [ht, min_eq_left hm]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add_left hearly _
  rw [hsum]
  apply hrestrict.trans
  rw [← hsplit, Finset.sum_union hdisj]
  change _ ≤ (∑ t ∈ I, (min (memory t) (t - a)) ^ 2) + 2 * B ^ 3
  have := Nat.add_le_add hleft hright
  omega

/-- The total movement weight obeys both bounds used by the published second variance branch. -/
theorem intervalWeight_le_both (memory : ℕ → ℕ) (T a b B : ℕ) (hab : a < b) (hBpos : 0 < B)
    (hlegal : ∀ t, memory t ≤ t) (hB : ∀ t, memory t ≤ B) :
    ∑ s ∈ Finset.Icc a b, movementWeight memory T s ≤
      2 * min (B ^ 2 * (b - a))
        (B ^ 4 + ∑ t ∈ Finset.Icc a b, (min (memory t) (t - a)) ^ 2) := by
  have hlen : (Finset.Icc a b).card ≤ 2 * (b - a) := by
    rw [Nat.card_Icc]
    omega
  have hfirst : ∑ s ∈ Finset.Icc a b, movementWeight memory T s ≤
      2 * (B ^ 2 * (b - a)) := by
    calc
      _ ≤ ∑ _ ∈ Finset.Icc a b, B ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ movementWeight_le_sq memory T s B hB
      _ = (Finset.Icc a b).card * B ^ 2 := by simp
      _ ≤ (2 * (b - a)) * B ^ 2 := Nat.mul_le_mul_right _ hlen
      _ = _ := by ring
  have hsecond := intervalWeight_le_clipped memory T a b B hab.le hlegal hB
  have hcubed : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hBpos (by decide)
  rw [← Nat.mul_min_mul_left]
  apply le_min hfirst
  omega

/-- A memoryless interval has at most `m` rounds referenced by later memory-`m` windows. -/
theorem memoryless_exposure_le (memory : ℕ → ℕ) (a b T m : ℕ) :
    let later (s : ℕ) := (Finset.Icc (b + 1) T).filter fun t ↦ memory t = m ∧ t - m ≤ s
    ((Finset.Icc a b).filter fun s ↦ (later s).Nonempty).card ≤ m := by
  intro later
  have hsub : ((Finset.Icc a b).filter fun s ↦ (later s).Nonempty) ⊆
      Finset.Icc (b + 1 - m) b := by
    intro s hs
    obtain ⟨hsI, t, ht⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht, _, hts⟩ := Finset.mem_filter.mp ht
    have hbt := (Finset.mem_Icc.mp ht).1
    exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hsI).2⟩
  apply (Finset.card_le_card hsub).trans
  rw [Nat.card_Icc]
  omega

section Energy

variable {ι : Type*}

/-- The first published variance branch follows from pointwise slope and weight bounds. -/
theorem weightedEnergy_le_first (I : Finset ι) (h c : ι → ℝ) {H G W : ℝ}
    (hh : ∀ t ∈ I, 0 ≤ h t ∧ h t ≤ H) (hc : ∀ t ∈ I, c t ≤ W) (hG : 0 ≤ G) :
    ∑ t ∈ I, (h t ^ 2 + G * c t * h t) ≤ (H + G * W) * ∑ t ∈ I, h t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have hcoef := add_le_add (hh t ht).2 (mul_le_mul_of_nonneg_left (hc t ht) hG)
  calc
    _ = (h t + G * c t) * h t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (hh t ht).1

/-- The second variance branch bounds the movement part by the total movement weight. -/
theorem weightedEnergy_le_second (I : Finset ι) (h c : ι → ℝ) {H G M : ℝ}
    (hh : ∀ t ∈ I, h t ≤ H) (hc : ∀ t ∈ I, 0 ≤ c t) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hM : ∑ t ∈ I, c t ≤ M) :
    ∑ t ∈ I, (h t ^ 2 + G * c t * h t) ≤ (∑ t ∈ I, h t ^ 2) + G * H * M := by
  rw [Finset.sum_add_distrib]
  apply add_le_add_left
  calc
    ∑ t ∈ I, G * c t * h t ≤ ∑ t ∈ I, (G * H) * c t := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      calc
        _ ≤ G * c t * H := mul_le_mul_of_nonneg_left (hh t ht)
          (mul_nonneg hG (hc t ht))
        _ = _ := by ring
    _ = G * H * ∑ t ∈ I, c t := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (mul_nonneg hG hH)

end Energy

#print axioms internalWindowEdge_pos
#print axioms route_eq_of_noCut
#print axioms path_mono_sublist
#print axioms sum_streamMotion_eq
#print axioms sum_streamRoundValues_eq
#print axioms filtered_interval_isInfix
#print axioms routedIntervalMotion_eq
#print axioms dyadic_rounding
#print axioms dyadic_total_le
#print axioms aggregate_stream_guarantees
#print axioms movementWeight_le_sq
#print axioms intervalWeight_le_clipped
#print axioms intervalWeight_le_both
#print axioms memoryless_exposure_le
#print axioms weightedEnergy_le_first
#print axioms weightedEnergy_le_second

end MovementRegret
