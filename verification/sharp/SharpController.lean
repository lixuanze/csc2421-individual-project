import SharpFeedbackStream
import SharpMiddle

/-! # Algorithm 3 as a causal map from round gradients to physical actions -/
namespace CSC2421.SharpController

open Finset SharpTrajectory SimultaneousPartition SharpRouting SharpTargetRun SharpWindow
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fifth (T : ℕ) : ℝ := (T:ℝ)^(1/5:ℝ)
def groups (T : ℕ) (p : ℕ → ℝ) := groupBlocks T (fifth T) (Real.sqrt T) p
def number (T : ℕ) (p : ℕ → ℝ) := groupCount T (fifth T) (Real.sqrt T) p
def mass (T : ℕ) (p : ℕ → ℝ) := weight (groups T p) (blockLength 1 p)
def size (T : ℕ) (p : ℕ → ℝ) := adjacent (mass T p)
def gradient (T : ℕ) (p : ℕ → ℝ) (v : ℕ → E) := feedback T (fifth T) (Real.sqrt T) p v
def targets (d : SharpLearner.Domain E) (T : ℕ) (p : ℕ → ℝ) (v : ℕ → E) : ℕ → E
  | 0 => d.start
  | j+1 => if j < number T p then
      target (SharpLearner.prediction d) (number T p) T (size T p) (gradient T p v) j else d.start

def action (d : SharpLearner.Domain E) (T : ℕ) (p : ℕ → ℝ) (v : ℕ → E) :=
  play (fifth T) (Real.sqrt T) p (targets d T p v)

theorem mass_real (T : ℕ) (p : ℕ → ℝ) (j : ℕ) :
    (mass T p j:ℝ) = groupMass T (fifth T) (Real.sqrt T) p j := by
  simp [mass,weight,groups,groupMass]

theorem mass_properties (T : ℕ) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    mass T p (number T p) = 0 ∧ (∑ j ∈ range (number T p), mass T p j) = T ∧
    ∀ j < number T p, 0 < mass T p j := by
  have hf : 0 ≤ fifth T := by dsimp [fifth]; positivity
  have hh (j : ℕ) := @group_nonempty_iff T j (fifth T) (Real.sqrt T) hf (Real.sqrt_nonneg _) p hp
  constructor
  · have he : groups T p (number T p) = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h ↦ (Nat.lt_irrefl _) ((hh _).mp h))
    simp [mass,weight,he]
  constructor
  · have h := mass_by_groupCount T hf (Real.sqrt_nonneg (T:ℝ)) p hp
    simp only [← mass_real] at h
    exact_mod_cast h
  · intro j hj
    have h := group_mass_pos ((hh j).mpr hj)
    rw [← mass_real] at h
    exact_mod_cast h

theorem size_properties {T : ℕ} (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) {j : ℕ}
    (hj : j < number T p) : 0 < size T p j ∧ size T p j ≤ 2*T := by
  obtain ⟨hz,hm,hpos⟩ := mass_properties T p hp
  exact ⟨lt_of_lt_of_le (hpos j hj) (Nat.le_add_right ..),
    (single_le_sum (f := size T p) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj)).trans
      (adjacent_total (mass T p) (number T p) T hz hm.le)⟩

omit [InnerProductSpace ℝ E] in
theorem block_norm {T : ℕ} (p : ℕ → ℝ) (v : ℕ → E) (hv : ∀ t < T, ‖v t‖ ≤ 1)
    {i : ℕ} (hi : i < T) : ‖blockGradient p v i‖ ≤ (blockLength 1 p i : ℝ) := by
  calc
    _ ≤ ∑ t ∈ sourceBlock 1 p i, ‖v t‖ := norm_sum_le ..
    _ ≤ ∑ _t ∈ sourceBlock 1 p i, (1:ℝ) :=
      sum_le_sum fun t ht ↦ hv t ((mem_Icc.mp ht).2.trans_lt hi)
    _ = _ := by simp [sourceBlock_card]

theorem gradient_norm {T : ℕ} (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) (v : ℕ → E)
    (hv : ∀ t < T, ‖v t‖ ≤ 1) (j : ℕ) : ‖gradient T p v j‖ ≤ (size T p j : ℝ) := by
  let F := fifth T
  let L := Real.sqrt (T:ℝ)
  have hf : 0 ≤ F := by dsimp [F,fifth]; positivity
  have hfraction (i : ℕ) := clock_fraction_range hf (Real.sqrt_nonneg (T:ℝ)) hp i
  have each (k i : ℕ) (hi : i ∈ groups T p k) : ‖blockGradient p v i‖ ≤ (blockLength 1 p i:ℝ) :=
    block_norm p v hv (mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1)
  have hR : ‖right T F L p v j‖ ≤ groupMass T F L p j :=
    SharpTargetFeedback.weighted_gradient_norm _ _ _ _ (fun i _ ↦
      ⟨(hfraction i).1,(hfraction i).2.le⟩) (each j)
  have hL : ‖left T F L p v (j+1)‖ ≤ groupMass T F L p (j+1) :=
    SharpTargetFeedback.weighted_gradient_norm _ _ _ _ (fun i _ ↦
      ⟨by linarith [(hfraction i).2],by linarith [(hfraction i).1]⟩) (each _)
  change ‖right T F L p v j + left T F L p v (j+1)‖ ≤ _
  apply (norm_add_le ..).trans
  simpa only [size, adjacent, Nat.cast_add, mass_real,F,L] using add_le_add hR hL

theorem targets_mem (d : SharpLearner.Domain E) {T : ℕ} (hT : 0<T) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (j : ℕ) :
    targets d T p v j ∈ d.X := by
  cases j with
  | zero => exact d.start_mem
  | succ j =>
    by_cases hj : j < number T p
    · let k := bin T (size T p j)
      let s := pool (number T p) T (size T p) (decide (j%2=1)) k
      have hm : j ∈ s := mem_filter.mpr ⟨mem_range.mpr hj, rfl, rfl⟩
      simp only [targets, if_pos hj, target]
      apply SharpLearner.prediction_mem
      · have hs := rank_le_card s (j+1)
        rw [rank_succ,if_pos hm] at hs
        exact Nat.lt_of_succ_le hs
      · intro t _
        apply localVector_bound
        intro i hi
        obtain ⟨hiJ, _, hik⟩ := mem_filter.mp hi
        have hhi := size_properties p hp (mem_range.mp hiJ)
        have hb := (bin_spec hhi.1 hhi.2).2.2
        rw [hik] at hb
        exact SharpClassScores.unit_feedback _ (by dsimp [scale]; positivity) (gradient_norm p hp v hv i) hb
    · simpa [targets, hj] using d.start_mem

theorem action_mem (d : SharpLearner.Domain E) {T : ℕ} (hT : 0<T) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (t : ℕ) :
    action d T p v t ∈ d.X :=
  play_mem (by dsimp [fifth]; positivity) (Real.sqrt_nonneg _) hp d.convex
    (targets_mem d hT p hp v hv) t

/-- The physical score attached to j depends only on gradients from groups j and j+1. -/
theorem gradient_past {T : ℕ} (p : ℕ → ℝ) (v w : ℕ → E) (i t : ℕ)
    (hi : i+1 < (clock (fifth T) (Real.sqrt T) p t).1) (h : ∀ s < t, v s = w s) :
    gradient T p v i = gradient T p w i := by
  let F := fifth T
  let L := Real.sqrt (T:ℝ)
  have same (j : ℕ) (hj : j ≤ i+1) (r : ℕ) (hr : r ∈ groups T p j) :
      blockGradient p v r = blockGradient p w r := by
    have hgrp := (mem_filter.mp hr).2
    have hrt : r < t := by
      by_contra! hge
      have he : (clock F L p t).1 ≤ (clock F L p r).1 := group_index_mono F L p hge
      change (clock F L p r).1 = j at hgrp
      change i+1 < (clock F L p t).1 at hi
      omega
    exact sum_congr rfl fun q hq ↦ h q ((mem_Icc.mp hq).2.trans_lt hrt)
  unfold gradient feedback right left
  exact congrArg₂ (·+·) (sum_congr rfl fun r hr ↦ congrArg _ (same _ (by omega) r hr))
    (sum_congr rfl fun r hr ↦ congrArg _ (same _ le_rfl r hr))

/-- Evaluating the displayed full-history formula at time t reads only observations before t. -/
theorem action_causal (d : SharpLearner.Domain E) (T : ℕ) (p : ℕ → ℝ) (v w : ℕ → E)
    (t : ℕ) (h : ∀ s < t, v s = w s) : action d T p v t = action d T p w t := by
  let F := fifth T
  let L := Real.sqrt (T:ℝ)
  let q := (clock F L p t).1
  have hz (i : ℕ) (hij : i ≤ q+1) : targets d T p v i = targets d T p w i := by
    cases i with
    | zero => rfl
    | succ j =>
      by_cases hj : j < number T p
      · simp only [targets, if_pos hj, target]
        apply SharpLearner.prediction_causal
        intro r hr
        apply localVector_past _ _ _ _ hr
        intro u hu huj
        have side := (mem_filter.mp hu).2.1
        have parity : u%2 = j%2 := by
          by_cases huv : u%2=1 <;> by_cases hjv : j%2=1 <;> simp_all
        have hgap : u+1 < q := by omega
        rw [gradient_past p v w u t hgap h]
      · simp [targets, hj]
  change (1-_) • targets d T p v q + _ • targets d T p v (q+1) = (1-_) • targets d T p w q + _ • targets d T p w (q+1)
  rw [hz q (by omega), hz (q+1) le_rfl]

/-- Aggregate score of the targets reached by running Algorithm 3 on physical round feedback. -/
theorem physical_middle : 0<middleConstant ∧ ∀ (d : SharpLearner.Domain E) (T a n : ℕ)
    (p : ℕ → ℝ) (v : ℕ → E) (u : E) (S : ℝ), 0<T → (∀ t, 0 ≤ p t) →
    (∀ t<T, ‖v t‖ ≤ 1) → u ∈ d.X → a+n ≤ number T p →
    (∑ i ∈ range (n+1), ∑ r ∈ groups T p (a+i), (blockLength 1 p r : ℝ)^2) ≤ S →
    (∑ i ∈ range n, inner (𝕜 := ℝ) (gradient T p v (a+i)) (targets d T p v (a+i+1)-u))
      ≤ middleConstant*fifth T*Real.sqrt S := by
  obtain ⟨hC,hall⟩ := @middle_bound E _ _
  refine ⟨hC,?_⟩
  intro d T a n p v u S hT hp hv hu hend hS
  obtain ⟨hw,hm,hpos⟩ := mass_properties T p hp
  have hF : 0 < fifth T := Real.rpow_pos_of_pos (by exact_mod_cast hT) _
  have hL : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  have count (j : ℕ) : ((groups T p j).card:ℝ) ≤
      1 + Real.sqrt T/fifth T + Real.sqrt ((mass T p j:ℝ)/fifth T) := by
    rw [mass_real]
    by_cases hn : (groups T p j).Nonempty
    · exact actual_group_card hF hL hp hn
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      positivity
  have hb := hall d T (number T p) a n (groups T p) (blockLength 1 p) (gradient T p v) u S
    hT hend hu hw hm.le hpos (fun j _ ↦ gradient_norm p hp v hv j) count hS
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hb
  intro i hi
  have hi' := mem_range.mp hi
  simp only [targets, if_pos (show a+i<number T p by omega)]
  rfl

end
end CSC2421.SharpController
