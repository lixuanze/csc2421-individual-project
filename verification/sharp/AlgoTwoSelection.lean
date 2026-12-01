import SimultaneousScheduleSensitive

/-! The cutoff and number of retained exits per group are selected once from the announced
normalized fees. The comparison against every candidate also certifies the uniform rate. -/

namespace CSC2421.AlgoTwoSelection

open Finset MovementRegret.SimultaneousAssembly MovementRegret.SimultaneousScheduleSensitive
open scoped Classical
noncomputable section

def pairs (T : ℕ) (p : ℕ → ℝ) : Finset (ℝ × ℕ) :=
  (cutoffCandidates T 1 p) ×ˢ Icc 1 (max T 1)

def factor (T : ℕ) (p : ℕ → ℝ) (s : ℝ × ℕ) : ℝ :=
  Real.sqrt (expensiveEnds T 1 p s.1).card + tunedLog T * Real.sqrt (s.2:ℝ) + s.1 / s.2

private theorem exists_choice (T : ℕ) (p : ℕ → ℝ) :
    ∃ s ∈ pairs T p, ∀ v ∈ pairs T p, factor T p s ≤ factor T p v := by
  apply exists_min_image
  exact ⟨(0,1), mem_product.mpr ⟨mem_insert_self _ _,mem_Icc.mpr ⟨le_rfl,le_max_right _ _⟩⟩⟩

/-- A fixed choice among minimizers, made before any gradients are supplied. -/
def choice (T : ℕ) (p : ℕ → ℝ) := (exists_choice T p).choose

theorem choice_mem (T : ℕ) (p : ℕ → ℝ) : choice T p ∈ pairs T p :=
  (exists_choice T p).choose_spec.1

theorem choice_le (T : ℕ) (p : ℕ → ℝ) {v : ℝ × ℕ} (hv : v ∈ pairs T p) :
    factor T p (choice T p) ≤ factor T p v :=
  (exists_choice T p).choose_spec.2 v hv

theorem log_one {T : ℕ} (hT : 1 ≤ T) : 1 ≤ tunedLog (T:ℝ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have h := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*T)
  unfold tunedLog
  linarith

theorem admissible {T : ℕ} (hT : 1 ≤ T) {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    {v : ℝ × ℕ} (hv : v ∈ pairs T p) : 0 ≤ v.1 ∧ 1 ≤ v.2 ∧ v.2 ≤ T := by
  rcases mem_product.mp hv with ⟨hr,hk⟩
  rw [max_eq_left hT] at hk
  refine ⟨?_,mem_Icc.mp hk⟩
  rcases mem_insert.mp hr with h | h
  · exact h.ge
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  rw [← hi, div_one]
  unfold exitPrice
  split <;> first | exact hp _ | exact le_rfl

theorem factor_nonneg {T : ℕ} (hT : 1 ≤ T) {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    {v : ℝ × ℕ} (hv : v ∈ pairs T p) : 0 ≤ factor T p v := by
  have hr := (admissible hT hp hv).1
  have hL := (show (0:ℝ) ≤ 1 by norm_num).trans (log_one hT)
  unfold factor
  positivity

/-- The optimizing pair achieves a concrete uniform bound without choosing a new pair per window. -/
theorem fifth_root {T : ℕ} (hT : 1 ≤ T) (p : ℕ → ℝ) :
    factor T p (choice T p) ≤ 23 * tunedRoot T := by
  obtain ⟨r,hr,K,hK,hKT,hcost⟩ := tuned_candidate_factor T hT (G:=1) (by norm_num) p
    (C:=1) (by norm_num)
  have hv : (r,K) ∈ pairs T p :=
    mem_product.mpr ⟨hr,mem_Icc.mpr ⟨hK,hKT.trans (le_max_left _ _)⟩⟩
  apply (choice_le T p hv).trans
  dsimp only [factor]
  nlinarith only [hcost,Real.sqrt_nonneg (K:ℝ)]

end
end CSC2421.AlgoTwoSelection
