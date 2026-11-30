import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-!
# Interval memory accounting

Natural-number subtraction represents the positive part in the report's counts. The
lemmas apply to any pseudometric action space and real-valued losses. The motivating
application is the Euclidean decision set with a supporting subgradient furnishing the
linearized loss difference.
-/

open Finset

namespace MovementRegret.MemoryAccounting

/-- Number of history coordinates in the interval's losses that precede its start. -/
def incomingCount (memory : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ t ∈ Icc a b, (memory t - (t - a))

/-- Weight of an internal transition in the distances from history positions in the interval. -/
def intervalCoeff (memory : ℕ → ℕ) (a b s : ℕ) : ℕ :=
  ∑ t ∈ Icc s b, (s - max a (t - memory t))

/-- Weight of a transition from all declared windows in the known schedule. -/
def fullCoeff (memory : ℕ → ℕ) (T s : ℕ) : ℕ :=
  ∑ t ∈ Icc s T, (memory t - (t - s))

/-- Movement weight retained by a learner that does not control the prescribed cuts. -/
def retainedCoeff (memory : ℕ → ℕ) (T : ℕ) (cuts : Finset ℕ) (s : ℕ) : ℕ :=
  if s ∈ cuts then 0 else fullCoeff memory T s

theorem incomingCount_le_fullCoeff (memory : ℕ → ℕ) {a b T : ℕ} (hbT : b ≤ T) :
    incomingCount memory a b ≤ fullCoeff memory T a := by
  unfold incomingCount fullCoeff
  exact Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hbT)
    (fun _ _ _ ↦ Nat.zero_le _)

theorem intervalCoeff_le_fullCoeff (memory : ℕ → ℕ) {a b T s : ℕ}
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t) :
    intervalCoeff memory a b s ≤ fullCoeff memory T s := by
  unfold intervalCoeff fullCoeff
  calc
    _ ≤ ∑ t ∈ Icc s b, (memory t - (t - s)) := by
      apply Finset.sum_le_sum
      intro t ht
      have hst := (Finset.mem_Icc.mp ht).1
      have hmt := hlegal t
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hbT)
      (fun _ _ _ ↦ Nat.zero_le _)

private lemma split_history (f : ℕ → ℝ) {a l t : ℕ} (hat : a ≤ t) :
    (∑ i ∈ Ico l t, f i) =
      (∑ i ∈ Ico l a, f i) + ∑ i ∈ Ico (max a l) t, f i := by
  by_cases hla : l ≤ a
  · rw [max_eq_left hla, sum_Ico_consecutive f hla hat]
  · have hal : a ≤ l := le_of_lt (Nat.lt_of_not_ge hla)
    simp [max_eq_right hal, Finset.Ico_eq_empty_of_le hal]

private lemma unfold_interval_weights (movement : ℕ → ℝ) (memory : ℕ → ℕ) (a b : ℕ) :
    (∑ t ∈ Icc a b, ∑ i ∈ Ico (max a (t - memory t)) t,
      ∑ s ∈ Ioc i t, movement s) =
      ∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * movement s := by
  classical
  calc
    _ = ∑ t ∈ Icc a b, ∑ i ∈ Ico (max a (t - memory t)) t,
        ∑ s ∈ Ioc a b, if i < s ∧ s ≤ t then movement s else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨hat, htb⟩ := Finset.mem_Icc.mp ht
      apply Finset.sum_congr rfl
      intro i hi
      have hai : a ≤ i := le_trans (le_max_left _ _) (Finset.mem_Ico.mp hi).1
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    _ = ∑ s ∈ Ioc a b, ∑ t ∈ Icc a b,
        ∑ i ∈ Ico (max a (t - memory t)) t,
          if i < s ∧ s ≤ t then movement s else 0 := by
      calc
        _ = ∑ t ∈ Icc a b, ∑ s ∈ Ioc a b,
            ∑ i ∈ Ico (max a (t - memory t)) t,
              if i < s ∧ s ≤ t then movement s else 0 :=
          Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have has := (Finset.mem_Ioc.mp hs).1
      unfold intervalCoeff
      push_cast
      rw [Finset.sum_mul]
      calc
        _ = ∑ t ∈ Icc a b,
            if s ≤ t then (↑(s - max a (t - memory t)) : ℝ) * movement s else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          by_cases hst : s ≤ t
          · simp only [hst, and_true, if_true]
            rw [← Finset.sum_filter]
            have heq : (Ico (max a (t - memory t)) t).filter (fun i ↦ i < s) =
                Ico (max a (t - memory t)) s := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_Ico]
              omega
            rw [heq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          · simp [hst]
        _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext t
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega

/-- Bounds all history-to-current distances by the incoming coordinates and internal moves. -/
theorem history_distance_le {X : Type*} [PseudoMetricSpace X] (z : ℕ → X)
    (memory : ℕ → ℕ) (a b : ℕ) (D : ℝ)
    (hlegal : ∀ t, memory t ≤ t) (hdiam : ∀ i j, dist (z i) (z j) ≤ D) :
    (∑ t ∈ Icc a b, ∑ i ∈ Ico (t - memory t) t, dist (z i) (z t)) ≤
      D * (incomingCount memory a b : ℝ) +
        ∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (z (s - 1)) (z s) := by
  calc
    _ ≤ ∑ t ∈ Icc a b, (D * (memory t - (t - a) : ℕ) +
        ∑ i ∈ Ico (max a (t - memory t)) t,
          ∑ s ∈ Ioc i t, dist (z (s - 1)) (z s)) := by
      apply Finset.sum_le_sum
      intro t ht
      have hat := (Finset.mem_Icc.mp ht).1
      rw [split_history _ hat]
      apply add_le_add
      · calc
          _ ≤ ∑ i ∈ Ico (t - memory t) a, D :=
            Finset.sum_le_sum (fun i _ ↦ hdiam i t)
          _ = _ := by
            have hmt := hlegal t
            have hcount : a - (t - memory t) = memory t - (t - a) := by omega
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hcount, mul_comm D]
      · apply Finset.sum_le_sum
        intro i hi
        have hit := (Finset.mem_Ico.mp hi).2.le
        calc
          _ ≤ ∑ r ∈ Ico i t, dist (z r) (z (r + 1)) := dist_le_Ico_sum_dist z hit
          _ = _ := by
            simpa [Nat.Ico_succ_succ] using
              (Finset.sum_Ico_add' (fun r ↦ dist (z (r - 1)) (z r)) i t 1)
    _ = _ := by
      rw [Finset.sum_add_distrib, unfold_interval_weights]
      unfold incomingCount
      push_cast
      rw [Finset.mul_sum]

/-- A common ceiling on the interval weights bounds the comparator path charge and the
incoming-coordinate charge, as in Result 2. -/
theorem history_charges_le_ceiling {X : Type*} [PseudoMetricSpace X] (u : ℕ → X)
    (memory : ℕ → ℕ) (a b T ceiling : ℕ) (G D : ℝ)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hab : a ≤ b) (hbT : b ≤ T)
    (hlegal : ∀ t, memory t ≤ t)
    (hceiling : ∀ s ∈ Icc a b, fullCoeff memory T s ≤ ceiling) :
    2 * G * D * (incomingCount memory a b : ℝ) +
      G * (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (u (s - 1)) (u s)) ≤
    G * ceiling * (2 * D + ∑ s ∈ Ioc a b, dist (u (s - 1)) (u s)) := by
  have hin : (incomingCount memory a b : ℝ) ≤ ceiling := by
    exact_mod_cast (incomingCount_le_fullCoeff memory hbT).trans
      (hceiling a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
  have hmove :
      (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (u (s - 1)) (u s)) ≤
      (ceiling : ℝ) * (∑ s ∈ Ioc a b, dist (u (s - 1)) (u s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨has, hsb⟩ := Finset.mem_Ioc.mp hs
    have h := (intervalCoeff_le_fullCoeff memory (a := a) hbT hlegal).trans
      (hceiling s (Finset.mem_Icc.mpr ⟨has.le, hsb⟩))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) dist_nonneg
  calc
    _ ≤ 2 * G * D * (ceiling : ℝ) +
        G * ((ceiling : ℝ) * ∑ s ∈ Ioc a b, dist (u (s - 1)) (u s)) :=
      add_le_add (mul_le_mul_of_nonneg_left hin (by positivity))
        (mul_le_mul_of_nonneg_left hmove hG)
    _ = _ := by ring

/-- Replacing coordinates one at a time establishes the joint finite-sum estimate from the
individual coordinate estimates. Here `depends` says that the loss reads only `window`. -/
theorem coordinate_sum_lipschitz {X : Type*} [PseudoMetricSpace X]
    (loss : (ℕ → X) → ℝ) (window : Finset ℕ) (G : ℝ)
    (depends : ∀ z w : ℕ → X, (∀ i ∈ window, z i = w i) → loss z = loss w)
    (hcoordinate : ∀ (z : ℕ → X) (i : ℕ), i ∈ window → ∀ y : X,
      |loss z - loss (Function.update z i y)| ≤ G * dist (z i) y)
    (z w : ℕ → X) :
    |loss z - loss w| ≤ G * ∑ i ∈ window, dist (z i) (w i) := by
  let edit (chosen : Finset ℕ) (i : ℕ) := if i ∈ chosen then w i else z i
  have bound (chosen : Finset ℕ) (hsub : chosen ⊆ window) :
      |loss z - loss (edit chosen)| ≤ G * ∑ i ∈ chosen, dist (z i) (w i) := by
    induction chosen using Finset.induction_on with
    | empty => simp [edit]
    | @insert i chosen hi ih =>
      have hsub' : chosen ⊆ window :=
        fun j hj ↦ hsub (Finset.mem_insert_of_mem hj)
      have hw : i ∈ window := hsub (Finset.mem_insert_self _ _)
      have hedit : edit (insert i chosen) = Function.update (edit chosen) i (w i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [edit]
        · simp [edit, hji, Function.update_of_ne]
      have step := hcoordinate (edit chosen) i hw (w i)
      rw [← hedit] at step
      simp only [edit, hi, if_false] at step
      calc
        _ ≤ |loss z - loss (edit chosen)| +
            |loss (edit chosen) - loss (edit (insert i chosen))| := abs_sub_le _ _ _
        _ ≤ _ := by
          simpa only [Finset.sum_insert hi, mul_add, add_comm] using
            add_le_add (ih hsub') step
  have hEq : loss (edit window) = loss w :=
    depends _ _ (fun i hi ↦ by simp [edit, hi])
  simpa only [hEq] using bound window (Finset.Subset.refl _)

private lemma diagonal_gap_le {X : Type*} [PseudoMetricSpace X]
    (loss : ℕ → (ℕ → X) → ℝ) (memory : ℕ → ℕ) (G : ℝ)
    (hlip : ∀ (t : ℕ) (z w : ℕ → X), |loss t z - loss t w| ≤
      G * ∑ i ∈ Icc (t - memory t) t, dist (z i) (w i))
    (t : ℕ) (z : ℕ → X) :
    |loss t z - loss t (fun _ ↦ z t)| ≤
      G * ∑ i ∈ Ico (t - memory t) t, dist (z i) (z t) := by
  have h := hlip t z (fun _ ↦ z t)
  rw [← Nat.Ico_succ_right, Finset.sum_Ico_succ_top (Nat.sub_le t (memory t))] at h
  simpa using h

/-- The interval's regret is bounded by its linearized diagonal differences, the exact internal
history weights of both paths, and the cost of both histories before the interval. -/
theorem history_regret_le_linearized {X : Type*} [PseudoMetricSpace X]
    (loss : ℕ → (ℕ → X) → ℝ) (x u : ℕ → X) (linear : ℕ → ℝ)
    (memory : ℕ → ℕ) (a b : ℕ) (G D : ℝ) (hG : 0 ≤ G)
    (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ i j, dist (x i) (x j) ≤ D) (hu : ∀ i j, dist (u i) (u j) ≤ D)
    (hlip : ∀ (t : ℕ) (z w : ℕ → X), |loss t z - loss t w| ≤
      G * ∑ i ∈ Icc (t - memory t) t, dist (z i) (w i))
    (hlin : ∀ t ∈ Icc a b, loss t (fun _ ↦ x t) - loss t (fun _ ↦ u t) ≤ linear t) :
    (∑ t ∈ Icc a b, (loss t x - loss t u)) ≤
      (∑ t ∈ Icc a b, linear t) + 2 * G * D * (incomingCount memory a b : ℝ) +
      G * (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (x (s - 1)) (x s)) +
      G * (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (u (s - 1)) (u s)) := by
  have hxsum := mul_le_mul_of_nonneg_left
    (history_distance_le x memory a b D hlegal hx) hG
  have husum := mul_le_mul_of_nonneg_left
    (history_distance_le u memory a b D hlegal hu) hG
  calc
    _ ≤ ∑ t ∈ Icc a b, (linear t +
        G * (∑ i ∈ Ico (t - memory t) t, dist (x i) (x t)) +
        G * (∑ i ∈ Ico (t - memory t) t, dist (u i) (u t))) := by
      apply Finset.sum_le_sum
      intro t ht
      have h₁ := (le_abs_self _).trans (diagonal_gap_le loss memory G hlip t x)
      have h₂ := (neg_le_abs _).trans (diagonal_gap_le loss memory G hlip t u)
      linarith [hlin t ht]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [mul_add] at hxsum husum
      linarith

/-- Positive cuts only remove learner movements. The comparator's original history correction
and the incoming history count are preserved. -/
theorem history_regret_le_with_cuts {X : Type*} [PseudoMetricSpace X]
    (loss : ℕ → (ℕ → X) → ℝ) (x u : ℕ → X) (linear : ℕ → ℝ)
    (memory : ℕ → ℕ) (a b T : ℕ) (cuts : Finset ℕ) (G D : ℝ) (hG : 0 ≤ G)
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ i j, dist (x i) (x j) ≤ D) (hu : ∀ i j, dist (u i) (u j) ≤ D)
    (hlip : ∀ (t : ℕ) (z w : ℕ → X), |loss t z - loss t w| ≤
      G * ∑ i ∈ Icc (t - memory t) t, dist (z i) (w i))
    (hlin : ∀ t ∈ Icc a b, loss t (fun _ ↦ x t) - loss t (fun _ ↦ u t) ≤ linear t) :
    (∑ t ∈ Icc a b, (loss t x - loss t u)) ≤
      (∑ t ∈ Icc a b, linear t) +
      G * (∑ s ∈ Ioc a b, (retainedCoeff memory T cuts s : ℝ) *
        dist (x (s - 1)) (x s)) +
      G * D * (∑ s ∈ (Ioc a b).filter (fun s ↦ s ∈ cuts),
        (intervalCoeff memory a b s : ℝ)) +
      2 * G * D * (incomingCount memory a b : ℝ) +
      G * (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (u (s - 1)) (u s)) := by
  have hmove :
      (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * dist (x (s - 1)) (x s)) ≤
        (∑ s ∈ Ioc a b, (retainedCoeff memory T cuts s : ℝ) * dist (x (s - 1)) (x s)) +
          D * (∑ s ∈ (Ioc a b).filter (fun s ↦ s ∈ cuts),
            (intervalCoeff memory a b s : ℝ)) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    by_cases hcut : s ∈ cuts
    · simp only [retainedCoeff, hcut, if_true, Nat.cast_zero, zero_mul, zero_add]
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hx (s - 1) s) (by positivity)
    · simp only [retainedCoeff, hcut, if_false, mul_zero, add_zero]
      have hw : (intervalCoeff memory a b s : ℝ) ≤ (fullCoeff memory T s : ℝ) := by
        exact_mod_cast intervalCoeff_le_fullCoeff memory (s := s) (a := a) hbT hlegal
      exact mul_le_mul_of_nonneg_right hw dist_nonneg
  have hreg := history_regret_le_linearized loss x u linear memory a b G D hG hlegal hx hu hlip hlin
  have hscaled := mul_le_mul_of_nonneg_left hmove hG
  rw [mul_add, ← mul_assoc] at hscaled
  linarith

#print axioms history_distance_le
#print axioms history_charges_le_ceiling
#print axioms coordinate_sum_lipschitz
#print axioms history_regret_le_linearized
#print axioms history_regret_le_with_cuts

end MovementRegret.MemoryAccounting
