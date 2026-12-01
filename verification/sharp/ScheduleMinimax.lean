import Mathlib.Tactic

/-!
# Finite kernels for the fixed-interval movement minimax bounds

The initial round of a block is indexed zero. Its `n` internal edges enter rounds `j + 1`,
with `j < n`. The projected action is scalar, and an arbitrary upper bound on its displacement
allows the signed-loss proof to be used with Euclidean movement.
-/

open Finset

namespace CSC2421.ScheduleMinimax

/-- Each edge increment contributes to each round at or after its arrival. -/
theorem block_telescoping (x : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ range (n + 1), (x t - x 0)) =
      ∑ j ∈ range n, ((n : ℝ) - j) * (x (j + 1) - x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      change (∑ t ∈ range (n + 1 + 1), (x t - x 0)) =
        ∑ j ∈ range (n + 1), ((↑(n + 1) : ℝ) - j) * (x (j + 1) - x j)
      rw [Finset.sum_range_succ (fun t ↦ x t - x 0) (n + 1),
        Finset.sum_range_succ (fun j ↦ ((↑(n + 1) : ℝ) - j) * (x (j + 1) - x j)) n]
      have hsplit : (∑ j ∈ range n, ((↑(n + 1) : ℝ) - j) * (x (j + 1) - x j)) =
          (∑ j ∈ range n, ((n : ℝ) - j) * (x (j + 1) - x j)) +
          ∑ j ∈ range n, (x (j + 1) - x j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      rw [hsplit, ← ih, Finset.sum_range_sub]
      push_cast
      ring

/-- A price-covered constant signed loss cannot gain from internal learner movement. -/
theorem signed_loss_freezing (x price move : ℕ → ℝ) (n : ℕ) {g G : ℝ} (hG : 0 ≤ G)
    (hg : |g| ≤ G) (hmove : ∀ j < n, |x (j + 1) - x j| ≤ move j)
    (hprice : ∀ j < n, G * ((n : ℝ) - j) ≤ price (j + 1)) :
    (∑ _t ∈ range (n + 1), g * x 0) ≤ (∑ t ∈ range (n + 1), g * x t) +
      ∑ j ∈ range n, price (j + 1) * move j := by
  have hdiff : ((∑ _t ∈ range (n + 1), g * x 0) - ∑ t ∈ range (n + 1), g * x t) =
      ∑ j ∈ range n, ((n : ℝ) - j) * (-g * (x (j + 1) - x j)) := by
    calc
      _ = -g * ∑ t ∈ range (n + 1), (x t - x 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [block_telescoping, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
  have hsum : (∑ j ∈ range n, ((n : ℝ) - j) * (-g * (x (j + 1) - x j))) ≤
      ∑ j ∈ range n, price (j + 1) * move j := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hn : 0 ≤ (n : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj'.le)
    have hd : 0 ≤ move j := (abs_nonneg _).trans (hmove j hj')
    have hlinear : -g * (x (j + 1) - x j) ≤ G * move j := by
      calc
        _ ≤ |-g * (x (j + 1) - x j)| := le_abs_self _
        _ = |g| * |x (j + 1) - x j| := by rw [abs_mul, abs_neg]
        _ ≤ _ := mul_le_mul hg (hmove j hj') (abs_nonneg _) hG
    calc
      _ ≤ ((n : ℝ) - j) * (G * move j) := mul_le_mul_of_nonneg_left hlinear hn
      _ = (G * ((n : ℝ) - j)) * move j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hprice j hj') hd
  linarith only [hdiff, hsum]

/-- Computing the backward block lengths scans the incoming prices from right to left. -/
noncomputable def backwardLengths (G : ℝ) : List ℝ → List ℕ
  | [] => [1]
  | price :: prices =>
    match backwardLengths G prices with
    | [] => [1]
    | length :: lengths =>
      if G * length ≤ price then (length + 1) :: lengths else 1 :: length :: lengths

/-- Each backward transition adds exactly one round to its partition. -/
theorem backwardLengths_sum (G : ℝ) (prices : List ℝ) :
    (backwardLengths G prices).sum = prices.length + 1 := by
  induction prices with
  | nil => simp [backwardLengths]
  | cons price prices ih =>
      cases h : backwardLengths G prices with
      | nil => simp [h] at ih
      | cons length lengths =>
          simp only [backwardLengths, h, List.length_cons, List.sum_cons] at ih ⊢
          split <;> simp only [List.sum_cons] <;> omega

/-- A greedy backward cut inside a valid block must extend past its right endpoint. -/
theorem backward_cut_extends {G price : ℝ} (hG : 0 < G) {s b r : ℕ}
    (hvalid : G * (↑(b + 1 - s) : ℝ) ≤ price)
    (hcut : price < G * (↑(r + 1 - s) : ℝ)) : b < r := by
  by_contra! hbr
  have hlen : r + 1 - s ≤ b + 1 - s := by omega
  have hmul := mul_le_mul_of_nonneg_left (show (↑(r + 1 - s) : ℝ) ≤ ↑(b + 1 - s) by
    exact_mod_cast hlen) hG.le
  exact (not_lt_of_ge hmul) (lt_of_le_of_lt hvalid hcut)

/-- A valid block cannot contain two backward cuts: the first successor ends too early. -/
theorem valid_block_no_two_cuts {G price : ℝ} (hG : 0 < G) {s₁ s₂ b r₁ : ℕ}
    (hs₂ : s₂ ≤ b) (hr₁ : r₁ < s₂) (hvalid : G * (↑(b + 1 - s₁) : ℝ) ≤ price)
    (hcut : price < G * (↑(r₁ + 1 - s₁) : ℝ)) : False := by
  have h := backward_cut_extends hG hvalid hcut
  omega

/-- When each valid block meets at most two backward blocks, the overlap lengths prove
the comparison of squared partition energies. Rows are valid blocks and columns are backward
blocks. The entries record the lengths of their intersections. -/
theorem two_overlap_energy {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (cell : ι → κ → ℝ) (hn : ∀ i ∈ rows, ∀ j ∈ cols, 0 ≤ cell i j)
    (hcard : ∀ i ∈ rows, (cols.filter (fun j ↦ cell i j ≠ 0)).card ≤ 2) :
    (∑ i ∈ rows, (∑ j ∈ cols, cell i j)^2) ≤ 2 * ∑ j ∈ cols, (∑ i ∈ rows, cell i j)^2 := by
  classical
  have hrow (i : ι) (hi : i ∈ rows) :
      (∑ j ∈ cols, cell i j)^2 ≤ 2 * ∑ j ∈ cols, (cell i j)^2 := by
    let active := cols.filter (fun j ↦ cell i j ≠ 0)
    have hsum : (∑ j ∈ active, cell i j) = ∑ j ∈ cols, cell i j := by
      unfold active
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : cell i j = 0 <;> simp [hj]
    have hsquare : (∑ j ∈ active, (cell i j)^2) ≤ ∑ j ∈ cols, (cell i j)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ ↦ sq_nonneg _)
    have htwo : (active.card : ℝ) ≤ 2 := by exact_mod_cast hcard i hi
    rw [← hsum]
    calc
      _ ≤ (active.card : ℝ) * ∑ j ∈ active, (cell i j)^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq active (fun _ ↦ (1 : ℝ)) (cell i)
      _ ≤ _ := mul_le_mul htwo hsquare (Finset.sum_nonneg (fun j _ ↦ sq_nonneg (cell i j)))
        (by norm_num)
  have hcol (j : κ) (hj : j ∈ cols) :
      (∑ i ∈ rows, (cell i j)^2) ≤ (∑ i ∈ rows, cell i j)^2 := by
    calc
      _ ≤ ∑ i ∈ rows, cell i j * (∑ l ∈ rows, cell l j) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l hl ↦ hn l hl j hj) hi)
          (hn i hi j hj)
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  calc
    _ ≤ ∑ i ∈ rows, 2 * ∑ j ∈ cols, (cell i j)^2 := Finset.sum_le_sum hrow
    _ = 2 * ∑ j ∈ cols, ∑ i ∈ rows, (cell i j)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcol) (by norm_num)

/-- Any internal edge of the last ceiling-half of a forward block covers its remaining loss. -/
theorem forward_suffix_covered {G price : ℝ} (hG : 0 ≤ G) {n j : ℕ}
    (hs : n / 2 < j) (hforward : G * j ≤ price) :
    G * (↑(n - j) : ℝ) ≤ price := by
  have hn : n - j ≤ j := by omega
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hG).trans hforward

/-- The retained forward suffix preserves at least a quarter of the squared length. -/
theorem forward_suffix_square (n : ℕ) : (n : ℝ)^2 ≤ 4 * (↑(n - n / 2) : ℝ)^2 := by
  have hnat : n ≤ 2 * (n - n / 2) := by omega
  have h : (n : ℝ) ≤ 2 * (↑(n - n / 2) : ℝ) := by exact_mod_cast hnat
  have hs := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ n) (by positivity)).mpr h
  nlinarith only [hs]

/-- One term of the forward adaptive step-size budget. -/
theorem forward_step_budget {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    (B - A) / Real.sqrt B ≤ 2 * (Real.sqrt B - Real.sqrt A) := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 hB)).2
  nlinarith only [Real.sq_sqrt hA, Real.sq_sqrt hB.le,
    sq_nonneg (Real.sqrt B - Real.sqrt A)]

/-- The forward adaptive score sums to twice the increase of the square-root potential. -/
theorem forward_budget (A : ℕ → ℝ) (n : ℕ) (hA : ∀ i < n, 0 ≤ A i)
    (hnext : ∀ i < n, 0 < A (i + 1)) :
    (∑ i ∈ range n, (A (i + 1) - A i) / Real.sqrt (A (i + 1))) ≤
      2 * (Real.sqrt (A n) - Real.sqrt (A 0)) := by
  calc
    _ ≤ ∑ i ∈ range n, 2 * (Real.sqrt (A (i + 1)) - Real.sqrt (A i)) :=
      Finset.sum_le_sum (fun i hi ↦ forward_step_budget (hA i (mem_range.mp hi))
        (hnext i (mem_range.mp hi)))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ Real.sqrt (A i))]

/-- Adjacent block-length products cost at most the sum of squared lengths. -/
theorem adjacent_products (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, a i * a (i + 1)) ≤ ∑ i ∈ range (n + 1), (a i)^2 := by
  let B := ∑ i ∈ range (n + 1), (a i)^2
  have h₁ : (∑ i ∈ range n, (a i)^2) ≤ B := by
    unfold B
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : (∑ i ∈ range n, (a (i + 1))^2) ≤ B := by
    unfold B
    rw [Finset.sum_range_succ' (fun i ↦ (a i)^2) n]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsum : (∑ i ∈ range n, 2 * (a i * a (i + 1))) ≤
      ∑ i ∈ range n, ((a i)^2 + (a (i + 1))^2) := by
    exact Finset.sum_le_sum (fun i _ ↦ by nlinarith only [sq_nonneg (a i - a (i + 1))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith only [h₁, h₂, hsum]

/-- The backward upper bound with its optimizing positive step size. -/
theorem backward_optimized {D G S : ℝ} (hD : 0 < D) (hG : 0 < G) (hS : 0 < S) :
    let η := D / (G * Real.sqrt (3 * S))
    D ^ 2 / (2 * η) + (3 / 2) * η * G ^ 2 * S = D * G * Real.sqrt (3 * S) := by
  let U := Real.sqrt (3 * S)
  have hU : 0 < U := Real.sqrt_pos.2 (by positivity)
  have hUs : U ^ 2 = 3 * S := Real.sq_sqrt (by positivity)
  change D ^ 2 / (2 * (D / (G * U))) + (3 / 2) * (D / (G * U)) * G ^ 2 * S = D * G * U
  rw [show S = U ^ 2 / 3 by linarith only [hUs]]
  field_simp [hD.ne', hG.ne', hU.ne']
  ring

/-- Finite weighted absolute moments. -/
noncomputable def moment {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, w i * |z i| ^ j

/-- Two finite Cauchy–Schwarz inequalities give the moment interpolation. -/
theorem moment_interpolation {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    moment s w z 2 ^ 3 ≤ moment s w z 1 ^ 2 * moment s w z 4 := by
  let m := moment s w z
  have hm (j : ℕ) : 0 ≤ m j := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _)
  have h12 : m 2 ^ 2 ≤ m 1 * m 3 := by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _))
      (fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _))
      (fun i _ ↦ by ring)
  have h23 : m 3 ^ 2 ≤ m 2 * m 4 := by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _))
      (fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _))
      (fun i _ ↦ by ring)
  change m 2 ^ 3 ≤ m 1 ^ 2 * m 4
  rcases (hm 2).eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (hm 4)
  · apply le_of_mul_le_mul_right _ hpos
    calc
      _ = (m 2 ^ 2)^2 := by ring
      _ ≤ (m 1 * m 3)^2 :=
        (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hm 1) (hm 3))).2 h12
      _ = m 1 ^ 2 * m 3 ^ 2 := by ring
      _ ≤ m 1 ^ 2 * (m 2 * m 4) := mul_le_mul_of_nonneg_left h23 (sq_nonneg _)
      _ = _ := by ring

/-- A fourth moment at most three times the squared second moment controls the absolute mean. -/
theorem rademacher_moment_bound {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {S : ℝ} (h₂ : moment s w z 2 = S)
    (h₄ : moment s w z 4 ≤ 3 * S ^ 2) : Real.sqrt (S / 3) ≤ moment s w z 1 := by
  have hS : 0 ≤ S := h₂ ▸ Finset.sum_nonneg (fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))
  have hM : 0 ≤ moment s w z 1 := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _)
  rcases hS.eq_or_lt with hz | hpos
  · rw [← hz, zero_div, Real.sqrt_zero]
    exact hM
  · apply Real.sqrt_le_iff.mpr
    refine ⟨hM, ?_⟩
    have hh : S ^ 3 ≤ moment s w z 1 ^ 2 * (3 * S ^ 2) := by
      have h := moment_interpolation s w z hw
      rw [h₂] at h
      exact h.trans (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
    have hmul : (S / 3) * S ^ 2 ≤ moment s w z 1 ^ 2 * S ^ 2 := by nlinarith only [hh]
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hpos)

/-- Average over independent signs, retaining every sign assignment with its multiplicity. -/
noncomputable def signAverage (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], x => f x
  | w :: ws, x => (signAverage f ws (x + w) + signAverage f ws (x - w)) / 2

/-- The sum of the specified powers of the deterministic weights. -/
noncomputable def powerSum (n : ℕ) (w : List ℝ) : ℝ :=
  (w.map (fun x ↦ x ^ n)).sum

/-- The exact second moment of a shifted sum of independent signed weights. -/
theorem signAverage_second (w : List ℝ) (x : ℝ) :
    signAverage (fun z ↦ z ^ 2) w x = x ^ 2 + powerSum 2 w := by
  induction w generalizing x with
  | nil => simp [signAverage, powerSum]
  | cons a w ih =>
      simp only [signAverage, ih, powerSum, List.map_cons, List.sum_cons]
      ring

/-- The exact fourth moment, including the diagonal correction to the Gaussian fourth moment. -/
theorem signAverage_fourth (w : List ℝ) (x : ℝ) :
    signAverage (fun z ↦ z ^ 4) w x =
      x ^ 4 + 6 * x ^ 2 * powerSum 2 w + 3 * (powerSum 2 w)^2 - 2 * powerSum 4 w := by
  induction w generalizing x with
  | nil => simp [signAverage, powerSum]
  | cons a w ih =>
      simp only [signAverage, ih, powerSum, List.map_cons, List.sum_cons]
      ring

/-- The centered signed fourth moment is at most three squared second moments. -/
theorem signAverage_fourth_le (w : List ℝ) :
    signAverage (fun z ↦ z ^ 4) w 0 ≤ 3 * (signAverage (fun z ↦ z ^ 2) w 0)^2 := by
  have hp : 0 ≤ powerSum 4 w := by
    induction w with
    | nil => simp [powerSum]
    | cons a w ih =>
        simp only [powerSum, List.map_cons, List.sum_cons] at ih ⊢
        exact add_nonneg (by positivity) ih
  rw [signAverage_fourth, signAverage_second]
  norm_num
  linarith only [hp]

private def SignAssignments : List ℝ → Type
  | [] => Unit
  | _ :: w => Bool × SignAssignments w

private instance signsFintype (w : List ℝ) : Fintype (SignAssignments w) := by
  induction w with
  | nil => exact (inferInstance : Fintype Unit)
  | cons a w ih =>
      letI := ih
      exact (inferInstance : Fintype (Bool × SignAssignments w))

private noncomputable def signedValue : (w : List ℝ) → SignAssignments w → ℝ → ℝ
  | [], _, x => x
  | a :: w, signs, x =>
      signedValue w signs.2 (if signs.1 then x + a else x - a)

private theorem signAverage_eq_sum (f : ℝ → ℝ) (w : List ℝ) (x : ℝ) :
    signAverage f w x = (∑ s : SignAssignments w, f (signedValue w s x)) /
      (2 : ℝ) ^ w.length := by
  induction w generalizing x with
  | nil =>
      change f x = (∑ _s : Unit, f x) / (2 : ℝ) ^ 0
      simp
  | cons a w ih =>
      change signAverage f (a :: w) x =
        (∑ s : Bool × SignAssignments w, f (signedValue w s.2 (if s.1 then x + a else x - a))) /
          (2 : ℝ) ^ (w.length + 1)
      simp only [signAverage, ih, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.false_eq_true, if_false, if_true, pow_succ]
      ring

/-- The absolute first moment of a centered signed sum controls its deterministic energy. -/
theorem signAverage_abs_lower (w : List ℝ) :
    Real.sqrt (powerSum 2 w / 3) ≤ signAverage (fun z ↦ |z|) w 0 := by
  let s : Finset (SignAssignments w) := Finset.univ
  let p := fun _ : SignAssignments w ↦ 1 / (2 : ℝ) ^ w.length
  let z := fun i : SignAssignments w ↦ signedValue w i 0
  have hident (k : ℕ) : signAverage (fun r ↦ |r| ^ k) w 0 = moment s p z k := by
    rw [signAverage_eq_sum]
    unfold moment
    change _ = ∑ i, (1 / (2 : ℝ) ^ w.length) * |signedValue w i 0| ^ k
    rw [← Finset.mul_sum]
    ring
  have heven₄ : (fun t : ℝ ↦ |t| ^ 4) = (fun t : ℝ ↦ t ^ 4) := by
    funext t
    calc
      _ = (|t| ^ 2)^2 := by ring
      _ = (t ^ 2)^2 := by rw [sq_abs]
      _ = _ := by ring
  have h₂ : moment s p z 2 = powerSum 2 w := by
    rw [← hident]
    simp only [sq_abs, signAverage_second, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  have h₄ : moment s p z 4 ≤ 3 * (powerSum 2 w)^2 := by
    rw [← hident, heven₄]
    have h := signAverage_fourth_le w
    rw [signAverage_second] at h
    norm_num at h
    exact h
  have h := rademacher_moment_bound s p z (fun _ _ ↦ by dsimp [p]; positivity) h₂ h₄
  rw [← hident] at h
  simpa only [pow_one] using h

#print axioms signed_loss_freezing
#print axioms backwardLengths_sum
#print axioms backward_cut_extends
#print axioms valid_block_no_two_cuts
#print axioms two_overlap_energy
#print axioms forward_suffix_covered
#print axioms forward_suffix_square
#print axioms forward_budget
#print axioms adjacent_products
#print axioms backward_optimized
#print axioms moment_interpolation
#print axioms rademacher_moment_bound
#print axioms signAverage_second
#print axioms signAverage_fourth
#print axioms signAverage_fourth_le
#print axioms signAverage_abs_lower

end CSC2421.ScheduleMinimax

/- Compatibility with the original schedule-sensitive verification suite. -/
namespace MovementRegret.ScheduleMinimax
export CSC2421.ScheduleMinimax (
  forward_suffix_covered)
end MovementRegret.ScheduleMinimax
