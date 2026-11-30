import ExposureTheorem
import LocalMovementTheorem
import Mathlib.Analysis.Convex.Slope

/-!
# Online memory policy from a scalar movement learner

Each round produces the action from the previous supporting slopes, then adds a
supporting slope of the newly revealed diagonal to the feedback history.
-/

namespace MovementRegret.MemoryPolicy

open Finset
open MemoryAccounting ExposureTheorem

noncomputable section

abbrev Loss := (ℕ → ℝ) → ℝ
abbrev LossStream := ℕ → Loss
abbrev LossPolicy := LossStream → ℕ → ℝ
abbrev Selector := (ℝ → ℝ) → ℝ → ℝ

/-- Use the full known memory schedule's nonnegative movement coefficients. -/
def memoryPrice (memory : ℕ → ℕ) (T s : ℕ) : ℝ :=
  fullCoeff memory T s

/-- Restrict a total scalar signal to the feasible interval. -/
def clip (x : ℝ) : ℝ :=
  max (-1) (min 1 x)

lemma abs_clip_le (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_eq {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  simp [clip, min_eq_right hr, max_eq_right hl]

/-- The unary loss obtained by repeating one action in every coordinate. -/
def diagonal (loss : Loss) (x : ℝ) : ℝ :=
  loss (fun _ ↦ x)

/-- At time t a loss policy may depend only on the functions revealed before t. -/
def Causal (X : LossPolicy) : Prop :=
  ∀ loss loss' t, (∀ s < t, loss s = loss' s) → X loss t = X loss' t

/-- A supporting slope on the closed feasible interval. -/
def IsSupportingSlope (g : ℝ → ℝ) (x p : ℝ) : Prop :=
  |p| ≤ 1 ∧ ∀ u, |u| ≤ 1 → g x - g u ≤ p * (x - u)

/-- Feedback prior to t, with unobserved entries set to zero. -/
def feedbackHistory (A : LocalMovement.Policy) (selector : Selector) (loss : LossStream) :
    ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 =>
    let prev := feedbackHistory A selector loss t
    let x := clip (A prev t)
    Function.update prev t (clip (selector (diagonal (loss t)) x))

/-- Act before processing the current loss. -/
def play (A : LocalMovement.Policy) (selector : Selector) : LossPolicy :=
  fun loss t ↦ clip (A (feedbackHistory A selector loss t) t)

/-- The slope computed after the current function has been revealed. -/
def revealedSlope (A : LocalMovement.Policy) (selector : Selector) (loss : LossStream)
    (t : ℕ) : ℝ :=
  clip (selector (diagonal (loss t)) (play A selector loss t))

lemma feedbackHistory_eq_slope {A : LocalMovement.Policy} {selector : Selector}
    {loss : LossStream} {s t : ℕ} (hst : s < t) :
    feedbackHistory A selector loss t s = revealedSlope A selector loss s := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s = t
    · subst s
      simp [feedbackHistory, revealedSlope, play]
    · have hst' : s < t := by omega
      simp [feedbackHistory, Function.update_of_ne hs, ih hst']

lemma feedbackHistory_congr (A : LocalMovement.Policy) (selector : Selector)
    {loss loss' : LossStream} (t : ℕ) (hagree : ∀ s < t, loss s = loss' s) :
    feedbackHistory A selector loss t = feedbackHistory A selector loss' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (fun s hs ↦ hagree s (by omega))
    have hcurrent := hagree t (Nat.lt_succ_self t)
    simp [feedbackHistory, hprev, hcurrent]

theorem play_causal (A : LocalMovement.Policy) (selector : Selector) :
    Causal (play A selector) := by
  intro loss loss' t hagree
  unfold play
  rw [feedbackHistory_congr A selector t hagree]

theorem play_feasible (A : LocalMovement.Policy) (selector : Selector)
    (loss : LossStream) (t : ℕ) : |play A selector loss t| ≤ 1 :=
  abs_clip_le _

theorem revealedSlope_feasible (A : LocalMovement.Policy) (selector : Selector)
    (loss : LossStream) (t : ℕ) : |revealedSlope A selector loss t| ≤ 1 :=
  abs_clip_le _

/-- In the guaranteed horizon, clipping the local learner's output leaves it unchanged. -/
theorem play_eq_linear_policy {A : LocalMovement.Policy} {memory : ℕ → ℕ}
    {T : ℕ} {L C : ℝ}
    (hA : LocalMovement.LocalGuarantee A (memoryPrice memory T) T L C)
    (selector : Selector) (loss : LossStream) {t : ℕ} (ht : t ≤ T) :
    play A selector loss t = A (revealedSlope A selector loss) t := by
  have hp := hA.1 (feedbackHistory A selector loss t) (revealedSlope A selector loss) t
    (fun _ hs ↦ feedbackHistory_eq_slope hs)
  have hf := (hA.2 _ (fun s _ ↦ revealedSlope_feasible A selector loss s)).1 t ht
  unfold play
  rw [hp, clip_eq hf]

/-- The local scalar movement guarantee supplies the exact input needed by exposure transfer. -/
theorem hasLocalMovementBound_of_local {A : LocalMovement.Policy} {memory : ℕ → ℕ}
    {T : ℕ} {L C : ℝ} {x h : ℕ → ℝ}
    (hA : LocalMovement.LocalGuarantee A (memoryPrice memory T) T L C)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hh : ∀ t ≤ T, |h t| ≤ 1)
    (hx : ∀ t ≤ T, x t = A h t) :
    HasLocalMovementBound (fullCoeff memory T) x h T (C * L ^ 2) := by
  refine ⟨mul_nonneg hC (sq_nonneg L), ?_⟩
  intro a b u hab hbT hu
  let P := (Icc a b).sup (fullCoeff memory T)
  let E := internalEnergy (fullCoeff memory T) h a b
  have hmax : LocalMovement.localMax (memoryPrice memory T) a b ≤ (P : ℝ) := by
    refine LocalMovement.localMax_le (memoryPrice memory T) (show 0 ≤ (P : ℝ) by positivity) ?_
    intro s hs
    unfold memoryPrice
    exact_mod_cast (Finset.le_sup (Ioc_subset_Icc_self hs) :
      fullCoeff memory T s ≤ (Icc a b).sup (fullCoeff memory T))
  have hscore : movementScore (fullCoeff memory T) x h u a b =
      LocalMovement.cost (memoryPrice memory T) h (A h) a b u := by
    unfold movementScore LocalMovement.cost memoryPrice
    congr 1
    · apply sum_congr rfl
      intro t ht
      rw [hx t ((mem_Icc.mp ht).2.trans hbT)]
    · apply sum_congr rfl
      intro t ht
      have htT := (mem_Ioc.mp ht).2.trans hbT
      rw [hx t htT, hx (t - 1) ((Nat.sub_le t 1).trans htT)]
  have hLt : L ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  rw [hscore]
  change LocalMovement.cost (memoryPrice memory T) h (A h) a b u ≤
    C * L ^ 2 * (1 + (P : ℝ) + Real.sqrt E)
  calc
    _ ≤ C * (L ^ 2 * (1 + LocalMovement.localMax (memoryPrice memory T) a b) +
        L * Real.sqrt E) := (hA.2 h hh).2 a b hab hbT u hu
    _ ≤ C * (L ^ 2 * (1 + (P : ℝ)) + L ^ 2 * Real.sqrt E) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hmax _) (sq_nonneg L))
          (mul_le_mul_of_nonneg_right hLt (Real.sqrt_nonneg E))) hC
    _ = _ := by ring

/-- The selected slope uses only the loss functions available after round t. -/
theorem revealedSlope_causal (A : LocalMovement.Policy) (selector : Selector)
    (loss loss' : LossStream) (t : ℕ) (hagree : ∀ s ≤ t, loss s = loss' s) :
    revealedSlope A selector loss t = revealedSlope A selector loss' t := by
  unfold revealedSlope
  rw [hagree t le_rfl, play_causal A selector loss loss' t (fun s hs ↦ hagree s hs.le)]

/-- The loss has the stated finite window and is 1-Lipschitz in each feasible coordinate. -/
structure CoordinateWindow (memory : ℕ → ℕ) (loss : LossStream) : Prop where
  depends : ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
    (∀ i ∈ Icc (t - memory t) t, z i = w i) → loss t z = loss t w
  coordinate : ∀ t (z : ℕ → ℝ), (∀ i, |z i| ≤ 1) →
    ∀ i ∈ Icc (t - memory t) t, ∀ y : ℝ, |y| ≤ 1 →
      |loss t z - loss t (Function.update z i y)| ≤ |z i - y|

/-- Convexity and unit Lipschitzness are required only on the feasible scalar interval. -/
def RegularDiagonal (g : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) g ∧
    ∀ y z, |y| ≤ 1 → |z| ≤ 1 → |g y - g z| ≤ |y - z|

/-- The supremum of left secants, with the endpoint lower bound included. -/
def supportingSelector : Selector :=
  fun g x ↦ sSup (insert (-1 : ℝ)
    ((fun y ↦ (g y - g x) / (y - x)) '' {y : ℝ | |y| ≤ 1 ∧ y < x}))

private lemma secant_abs_le {g : ℝ → ℝ} {x y : ℝ} (hg : RegularDiagonal g)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hne : y ≠ x) :
    |(g y - g x) / (y - x)| ≤ 1 := by
  rw [abs_div]
  exact (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr (hg.2 y x hy hx)

/-- The canonical selector is valid also at both feasible endpoints. -/
theorem supportingSelector_correct {g : ℝ → ℝ} {x : ℝ}
    (hg : RegularDiagonal g) (hx : |x| ≤ 1) :
    IsSupportingSlope g x (supportingSelector g x) := by
  let S := insert (-1 : ℝ) ((fun y ↦ (g y - g x) / (y - x)) '' {y : ℝ | |y| ≤ 1 ∧ y < x})
  have hne : S.Nonempty := ⟨-1, Set.mem_insert _ _⟩
  have hupper : ∀ q ∈ S, q ≤ 1 := by
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨y, hy, rfl⟩
    · norm_num
    · exact (abs_le.mp (secant_abs_le hg hx hy.1 hy.2.ne)).2
  have hbdd : BddAbove S := ⟨1, hupper⟩
  change |sSup S| ≤ 1 ∧ ∀ u, |u| ≤ 1 → g x - g u ≤ sSup S * (x - u)
  refine ⟨abs_le.mpr ⟨le_csSup hbdd (Set.mem_insert _ _), csSup_le hne hupper⟩, ?_⟩
  intro u hu
  rcases lt_trichotomy u x with hux | heq | hxu
  · have hs : (g u - g x) / (u - x) ∈ S :=
      Set.mem_insert_of_mem _ ⟨u, ⟨hu, hux⟩, rfl⟩
    have hmult := (div_le_iff_of_neg (by linarith : u - x < 0)).mp (le_csSup hbdd hs)
    nlinarith only [hmult]
  · subst u
    simp
  · have hright : sSup S ≤ (g u - g x) / (u - x) := by
      apply csSup_le hne
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | ⟨y, hy, rfl⟩
      · exact (abs_le.mp (secant_abs_le hg hx hu hxu.ne')).1
      · exact hg.1.secant_mono (abs_le.mp hx) (abs_le.mp hy.1) (abs_le.mp hu)
          hy.2.ne hxu.ne' (hy.2.le.trans hxu.le)
    have hmult := (le_div_iff₀ (by linarith : 0 < u - x)).mp hright
    nlinarith only [hmult]

/-- The worst regret against a constant action on the original memory histories. -/
def worstHistoryRegret (loss : LossStream) (x : ℕ → ℝ) (a b : ℕ) : ℝ :=
  sSup ((fun u : ℝ ↦ ∑ t ∈ Icc a b, (loss t x - loss t (fun _ ↦ u))) ''
    {u : ℝ | |u| ≤ 1})

/-- The best cut certificate with the exposure term on the realized slope stream. -/
def exposureOracleBound (memory : ℕ → ℕ) (h : ℕ → ℝ) (T a b : ℕ) (K : ℝ) : ℝ :=
  20 * max 1 K * ((bandBudget T : ℝ) *
    (allCuts T).inf' (allCuts_nonempty T)
      (fun F ↦ cutCertificate memory h F a b T (retainedIntervalCap memory F T a b)) +
    exposedSlopes memory h a b T)

/-- The feedback recursion transfers the guarantee for any valid supplied selector. -/
theorem memory_oracle_of_local_with_selector {A : LocalMovement.Policy} {memory : ℕ → ℕ}
    {T : ℕ} {L C : ℝ}
    (hA : LocalMovement.LocalGuarantee A (memoryPrice memory T) T L C)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hlegal : ∀ t, memory t ≤ t)
    (selector : Selector) (loss : LossStream) (hwindow : CoordinateWindow memory loss)
    (hselector : ∀ t ≤ T, ∀ x, |x| ≤ 1 →
      IsSupportingSlope (diagonal (loss t)) x (selector (diagonal (loss t)) x))
    (a b : ℕ) (hbT : b ≤ T) :
    worstHistoryRegret loss (play A selector loss) a b ≤
      exposureOracleBound memory (revealedSlope A selector loss) T a b (C * L ^ 2) := by
  have hx := play_feasible A selector loss
  have hh := revealedSlope_feasible A selector loss
  have hmov := hasLocalMovementBound_of_local hA hL hC (fun t _ ↦ hh t)
    (fun t ht ↦ play_eq_linear_policy hA selector loss ht)
  have hlip := window_lipschitz_of_coordinate loss memory hwindow.depends hwindow.coordinate
  apply worst_history_le_all_cuts loss memory _ _ hbT hlegal hx hh hlip _ hmov
  intro u hu t ht
  have htT := (mem_Icc.mp ht).2.trans hbT
  have hsel := hselector t htT _ (hx t)
  have hsupport := hsel.2 u hu
  unfold revealedSlope
  rw [clip_eq hsel.1]
  exact hsupport

/-- A single causal memory policy, with feedback using only the revealed loss, inherits
the interval-local movement learner's best-cut oracle bound on every scoring interval. -/
theorem exists_causal_memory_policy {memory : ℕ → ℕ} {T : ℕ} {L C : ℝ}
    (hA : ∃ A, LocalMovement.LocalGuarantee A (memoryPrice memory T) T L C)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hlegal : ∀ t, memory t ≤ t) :
    ∃ (X : LossPolicy) (H : LossStream → ℕ → ℝ),
      Causal X ∧ (∀ loss t, |X loss t| ≤ 1) ∧ (∀ loss t, |H loss t| ≤ 1) ∧
      (∀ loss loss' t, (∀ s ≤ t, loss s = loss' s) → H loss t = H loss' t) ∧
      (∀ loss : LossStream, (∀ t ≤ T, RegularDiagonal (diagonal (loss t))) →
        ∀ t ≤ T, IsSupportingSlope (diagonal (loss t)) (X loss t) (H loss t)) ∧
      ∀ (loss : LossStream), CoordinateWindow memory loss →
        (∀ t ≤ T, RegularDiagonal (diagonal (loss t))) →
        ∀ a b, b ≤ T → worstHistoryRegret loss (X loss) a b ≤
          exposureOracleBound memory (H loss) T a b (C * L ^ 2) := by
  obtain ⟨A, hAlocal⟩ := hA
  refine ⟨play A supportingSelector, revealedSlope A supportingSelector,
    play_causal _ _, play_feasible _ _, revealedSlope_feasible _ _,
    revealedSlope_causal _ _, ?_, ?_⟩
  · intro loss hdiag t ht
    have hs := supportingSelector_correct (hdiag t ht) (play_feasible A supportingSelector loss t)
    unfold revealedSlope
    rw [clip_eq hs.1]
    exact hs
  · intro loss hwindow hdiag a b hbT
    exact memory_oracle_of_local_with_selector hAlocal hL hC hlegal _ loss hwindow
      (fun t ht _ hx ↦ supportingSelector_correct (hdiag t ht) hx) a b hbT

#print axioms hasLocalMovementBound_of_local
#print axioms supportingSelector_correct
#print axioms memory_oracle_of_local_with_selector
#print axioms exists_causal_memory_policy

end

end MovementRegret.MemoryPolicy
