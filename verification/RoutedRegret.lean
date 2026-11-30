import Grouping
import MemoryAccounting

/-!
# Conditional interval guarantee

Combines the formalized memory accounting and grouping. A per-stream movement guarantee
is the explicit mathematical input from Jacobsen et al., Theorem 4.2. The factor `K`
can be chosen uniformly for the streams to cover the constants and logarithms in their
bound. All terms in the history correction are kept explicit.
-/

open Finset

namespace MovementRegret

private lemma listInterval_sum (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ((List.range' a (b + 1 - a)).map f).sum = ∑ s ∈ Icc a b, f s := by
  rw [← List.sum_toFinset f (List.nodup_range' 1),
    List.toFinset_range'_1]
  rw [show a + (b + 1 - a) = b + 1 by omega, Nat.Ico_succ_right]

private lemma motionSome_sum (w : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) (a n : ℕ) :
    motionFrom w δ (some a) (List.range' (a + 1) n) =
      ((List.range' (a + 1) n).map (fun s ↦ w s * δ (s - 1) s)).sum := by
  induction n generalizing a with
  | zero => simp [motionFrom]
  | succ n ih =>
    rw [List.range'_succ]
    simp only [motionFrom, Option.elim, List.map_cons, List.sum_cons, Nat.add_sub_cancel]
    rw [ih]

private lemma motionInterval_sum (w : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) :
    motionFrom w δ none (List.range' a (b + 1 - a)) =
      ∑ s ∈ Ioc a b, w s * δ (s - 1) s := by
  rw [show b + 1 - a = b - a + 1 by omega, List.range'_succ]
  simp only [motionFrom, Option.elim, zero_add]
  rw [motionSome_sum]
  by_cases h : a = b
  · subst b
    simp
  · have hab' : a + 1 ≤ b := by omega
    rw [show b - a = b + 1 - (a + 1) by omega, listInterval_sum _ hab']
    congr 1
    ext s
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega

private lemma pathFrom_nonneg {α : Type*} (δ : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ δ x y) (x : α) (l : List α) : 0 ≤ pathFrom δ x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons y ys ih => exact add_nonneg (hn x y) (ih y)

private lemma path_nonneg {α : Type*} (δ : α → α → ℝ)
    (hn : ∀ x y, 0 ≤ δ x y) (l : List α) : 0 ≤ path δ l := by
  cases l with
  | nil => exact le_rfl
  | cons x xs => exact pathFrom_nonneg δ hn x xs

/-- The summed interval bound for a run with prescribed cuts. Each stream is an
interval of its full stream, and the per-stream regret hypothesis is the only use of the
movement learner's external guarantee. A zero-weight cut is free. Both histories in the
actual memory losses are still charged according to the original schedule. -/
theorem grouped_regret_with_cuts {X κ : Type*} [PseudoMetricSpace X] [Fintype κ]
    [DecidableEq κ] (loss : ℕ → (ℕ → X) → ℝ) (x u : ℕ → X) (linear energy : ℕ → ℝ)
    (memory : ℕ → ℕ) (a b T : ℕ) (cuts : Finset ℕ) (group : ℕ → κ)
    (ceiling : κ → ℝ) (G D H C K : ℝ) (hG : 0 ≤ G) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hK : 0 < K) (hab : a ≤ b) (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ i j, dist (x i) (x j) ≤ D) (hu : ∀ i j, dist (u i) (u j) ≤ D)
    (hlip : ∀ (t : ℕ) (z w : ℕ → X), |loss t z - loss t w| ≤
      G * ∑ i ∈ Icc (t - memory t) t, dist (z i) (w i))
    (hlin : ∀ t ∈ Icc a b, loss t (fun _ ↦ x t) - loss t (fun _ ↦ u t) ≤ linear t)
    (he : ∀ t, 0 ≤ energy t) (hceil : ∀ j, 0 ≤ ceiling j) (hC : ∑ j, ceiling j ≤ C) :
    let rounds := List.range' a (b + 1 - a)
    let cut (s : ℕ) : Bool := decide (s ∈ cuts)
    let route (t : ℕ) := group (component cut t)
    let stream (j : κ) := rounds.filter fun t ↦ route t == j
    let w (s : ℕ) := G * (MemoryAccounting.retainedCoeff memory T cuts s : ℝ)
    let δx (r s : ℕ) := dist (x r) (x s)
    let δu (r s : ℕ) := dist (u r) (u s)
    let P := path δu rounds
    let Pj (j : κ) := path δu (stream j)
    let Ej (j : κ) := ((stream j).map energy).sum
    let cost (j : κ) := ((stream j).map linear).sum + motionFrom w δx none (stream j)
    (∀ j, cost j / K ≤ (D + Pj j) * (H + G * ceiling j) +
      Real.sqrt (D ^ 2 + D * Pj j) * Real.sqrt (Ej j)) →
    (∑ t ∈ Icc a b, (loss t x - loss t u)) ≤
      K * ((D + P) * ((Fintype.card κ : ℝ) * H + G * C) +
        Real.sqrt (D ^ 2 + D * P) *
          (Real.sqrt (Fintype.card κ : ℝ) * Real.sqrt (∑ t ∈ Icc a b, energy t))) +
      G * D * (∑ s ∈ (Ioc a b).filter (fun s ↦ s ∈ cuts),
        (MemoryAccounting.intervalCoeff memory a b s : ℝ)) +
      2 * G * D * (MemoryAccounting.incomingCount memory a b : ℝ) +
      G * (∑ s ∈ Ioc a b, (MemoryAccounting.intervalCoeff memory a b s : ℝ) *
        dist (u (s - 1)) (u s)) := by
  intro rounds cut route stream w δx δu P Pj Ej cost hstream
  have hpath : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ Pj j ∧ Pj j ≤ P := by
    intro j _
    exact ⟨path_nonneg δu (fun _ _ ↦ dist_nonneg) _,
      path_mono_sublist δu (fun _ _ ↦ dist_nonneg) (fun _ _ _ ↦ dist_triangle _ _ _)
        List.filter_sublist⟩
  have henergy : ∀ j, 0 ≤ Ej j := by
    intro j
    apply List.sum_nonneg
    intro value hv
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact he t
  have heq : ∑ j, Ej j = ∑ t ∈ Icc a b, energy t :=
    (sum_streamRoundValues_eq route energy rounds).trans (listInterval_sum _ hab)
  have hsum :=
    aggregate_stream_guarantees Finset.univ (fun j ↦ cost j / K) Pj ceiling Ej
      hD (path_nonneg δu (fun _ _ ↦ dist_nonneg) _) hH hG hpath (fun j _ ↦ hceil j)
      henergy hC (fun j _ ↦ hstream j)
  rw [← Finset.sum_div, heq, Finset.card_univ] at hsum
  have hsum' := (div_le_iff₀ hK).mp hsum
  rw [mul_comm _ K] at hsum'
  have hsplit : ∑ j, cost j = (∑ t ∈ Icc a b, linear t) +
      G * (∑ s ∈ Ioc a b, (MemoryAccounting.retainedCoeff memory T cuts s : ℝ) *
        dist (x (s - 1)) (x s)) := by
    change (∑ j, (((stream j).map linear).sum + motionFrom w δx none (stream j))) = _
    rw [Finset.sum_add_distrib]
    have hlinear := (sum_streamRoundValues_eq route linear rounds).trans (listInterval_sum _ hab)
    rw [hlinear]
    have hw : w = fun s ↦ if cut s then 0 else
        G * (MemoryAccounting.fullCoeff memory T s : ℝ) := by
      funext s
      by_cases hs : s ∈ cuts <;> simp [w, cut, MemoryAccounting.retainedCoeff, hs]
    have hmotion :
        ∑ j, motionFrom w δx none (stream j) = motionFrom w δx none rounds := by
      rw [hw]
      simpa only [stream, route, rounds] using
        routedIntervalMotion_eq group cut (fun s ↦ G * (MemoryAccounting.fullCoeff memory T s : ℝ))
          δx a (b + 1 - a)
    rw [hmotion, motionInterval_sum _ _ hab, Finset.mul_sum]
    simp only [w, δx, mul_assoc]
  rw [hsplit] at hsum'
  have hmem := MemoryAccounting.history_regret_le_with_cuts
    loss x u linear memory a b T cuts G D hG hbT hlegal hx hu hlip hlin
  linarith

#print axioms grouped_regret_with_cuts

end MovementRegret
