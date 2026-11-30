import SimultaneousGroups
import VariableOutgoing
import SimultaneousPartition
import SimultaneousInterpolation

/-!
# A scalar auxiliary policy for simultaneous group regret

The signed group scores are divided by two so that endpoint charges are on the
unit-diameter scale. The outgoing learner can pay the original outgoing coefficient,
which dominates the coefficient needed for the rescaled action displacement.
-/

open Finset

namespace MovementRegret.SimultaneousScalarGroups

open SimultaneousGroups LocalMovement MovementBudgets VariableOutgoing

noncomputable section

/-- The auxiliary target policy uses known group lengths as its predictable score caps. -/
def scalar_group_policy (T : ℕ) (W : ℕ → ℝ) : LocalMovement.Policy :=
  fun g ↦ VariableOutgoing.policy T (fun t ↦ max 1 (W t)) (fun t ↦ 2 * W t)
    (fun t ↦ g t / 2)

private theorem twice_horizon_le_cap (T : ℕ) : 2 * (T : ℝ) ≤ auxiliaryCap T := by
  have hT : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hT₂ : (T : ℝ) ≤ ((T : ℝ) + 1)^2 := by nlinarith only [hT, sq_nonneg (T : ℝ)]
  have hlevel : (1 : ℝ) ≤ DelaySchedule.levelCount T := by
    exact_mod_cast LocalMovement.levelCount_positive T
  calc
    _ ≤ 2 * ((T : ℝ) + 1)^2 := mul_le_mul_of_nonneg_left hT₂ (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ DelaySchedule.levelCount T + 1 by
      linarith only [hlevel]) (sq_nonneg _)).trans (auxiliary_cap T)

/-- One causal target sequence controls all complete group intervals. -/
theorem scalar_group_guarantee (T : ℕ) (W : ℕ → ℝ) (hW : ∀ t, 0 ≤ W t)
    (hWT : ∀ t, W t ≤ (T : ℝ)) :
    LocalMovement.Causal (scalar_group_policy T W) ∧
    ∀ g : ℕ → ℝ, (∀ t ≤ T, |g t| ≤ W t) →
      (∀ t ≤ T, |scalar_group_policy T W g t| ≤ 1) ∧
      ∀ a b : ℕ, a ≤ b → b ≤ T → (∀ t ∈ Icc a b, 1 ≤ W t) → ∀ u : ℝ, |u| ≤ 1 →
        (∑ t ∈ Icc a b, (g t * (scalar_group_policy T W g t - u) +
          2 * W t * |scalar_group_policy T W g t - scalar_group_policy T W g (t - 1)|)) ≤
          149400 * logBudget T * Real.sqrt (massSq W a b) := by
  let H := fun t ↦ max 1 (W t)
  let μ := fun t ↦ 2 * W t
  let L := logBudget T
  have hL : 1 ≤ L :=
    (show (1 : ℝ) ≤ DelaySchedule.levelCount T by
      exact_mod_cast LocalMovement.levelCount_positive T).trans (level_le_logBudget T)
  have hH₁ (t : ℕ) : 1 ≤ H t := le_max_left _ _
  have hHmax (t : ℕ) : H t ≤ (T : ℝ) + 1 :=
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) T]) (by linarith [hWT t])
  have hμ (t : ℕ) : 0 ≤ μ (t + 1) := mul_nonneg (by norm_num) (hW (t + 1))
  have hμcap (t : ℕ) : μ (t + 1) ≤ auxiliaryCap T :=
    (mul_le_mul_of_nonneg_left (hWT (t + 1)) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (twice_horizon_le_cap T)
  have learner := variable_outgoing T H μ hH₁ hHmax hμ hμcap
  constructor
  · intro g g' t hagree
    apply learner.causal
    intro s hs
    rw [hagree s hs]
  · intro g hg
    let g' := fun t ↦ g t / 2
    let x := scalar_group_policy T W g
    have hg' (t : ℕ) (ht : t ≤ T) : |g' t| ≤ W t := by
      change |g t / 2| ≤ W t
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hg t ht, hW t]
    obtain ⟨hx, hout⟩ := learner.guarantee g' (fun t ht ↦ (hg' t ht).trans (le_max_right _ _))
    refine ⟨hx, ?_⟩
    intro a b hab hb hw u hu
    let score := fun t ↦ g' t * (x t - u)
    let move := fun t ↦ |x t - x (t - 1)| / 2
    have hx' (t : ℕ) (ht : t ≤ T) : |x t| ≤ 1 := hx t ht
    have hLast : score b ≤ W b := by
      have hdiff : |x b - u| ≤ 2 := by
        linarith [abs_sub (x b) u, hx' b hb]
      have hbound : |g' b| * |x b - u| ≤ W b := by
        rw [show |g' b| = |g b| / 2 by simp [g', abs_div]]
        have h := mul_le_mul (hg b hb) hdiff (abs_nonneg _) (hW b)
        nlinarith only [h]
      exact (le_abs_self (score b)).trans (by simpa only [score, abs_mul] using hbound)
    have hMove : move a ≤ 1 := by
      have hdiff : |x a - x (a - 1)| ≤ 2 := by
        linarith [abs_sub (x a) (x (a - 1)), hx' a (hab.trans hb),
          hx' (a - 1) ((Nat.sub_le a 1).trans (hab.trans hb))]
      dsimp [move]
      linarith only [hdiff]
    have hOut (M : ℝ) (hM : 1 ≤ M) (hcap : ∀ t ∈ Ico a b, W t + 2 * W (t + 1) ≤ M) :
        (∑ t ∈ Ico a b, (score t + 2 * W (t + 1) * move (t + 1))) ≤
          8300 * (L * M + Real.sqrt (L * SimultaneousGroups.energy W g' a b) + 1) := by
      have hcap' (t : ℕ) (ht : t ∈ Ico a b) : H t + μ (t + 1) ≤ M := by
        have ht' : t ∈ Icc a b := mem_Icc.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.le⟩
        change max 1 (W t) + 2 * W (t + 1) ≤ M
        rw [max_eq_right (hw t ht')]
        exact hcap t ht
      have h : LocalMovement.outgoingCost μ g' x a b u ≤
          8300 * (L * M + Real.sqrt (L * SimultaneousGroups.energy W g' a b) + 1) :=
        hout a b hab hb M u hM hu hcap'
      refine le_trans ?_ h
      rw [LocalMovement.outgoingCost, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro t _
      simp only [score, move, μ, Nat.add_sub_cancel]
      have hp : 0 ≤ 2 * W (t + 1) * |x (t + 1) - x t| := by
        exact mul_nonneg (mul_nonneg (by norm_num) (hW _)) (abs_nonneg _)
      nlinarith only [hp]
    have hgroup := group_cost_of_outgoing W g' score move hab (by norm_num : (1 : ℝ) ≤ 8300)
      hL hw (fun t ht ↦ hg' t ((mem_Ico.mp ht).2.le.trans hb)) hLast hMove hOut
    have hdouble :
        (∑ t ∈ Icc a b, (g t * (x t - u) + 2 * W t * |x t - x (t - 1)|)) =
          2 * ∑ t ∈ Icc a b, (score t + 2 * W t * move t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      dsimp [score, move, g']
      ring
    change (∑ t ∈ Icc a b, (g t * (x t - u) + 2 * W t * |x t - x (t - 1)|)) ≤ _
    rw [hdouble]
    change _ ≤ 149400 * L * Real.sqrt (massSq W a b)
    linarith only [hgroup]

#print axioms scalar_group_guarantee

/-- Cardinality of the light rounds supplying one macro score. -/
def realGroupMass (T K M : ℕ) (G : ℝ) (price : ℕ → ℝ) (j : ℕ) : ℝ :=
  (SimultaneousInterpolation.groupRounds T K (SimultaneousPartition.lightEnd T M G price)
    (SimultaneousPartition.lightRound T M G price) j).card

theorem realGroupMass_bounds (T K M : ℕ) (G : ℝ) (price : ℕ → ℝ) (j : ℕ) :
    0 ≤ realGroupMass T K M G price j ∧ realGroupMass T K M G price j ≤ (T : ℝ) := by
  unfold realGroupMass
  refine ⟨by positivity, ?_⟩
  have h := Finset.card_filter_le (Finset.range T) (fun t ↦
    SimultaneousPartition.lightRound T M G price t = true ∧
    SimultaneousInterpolation.lightCount (SimultaneousPartition.lightEnd T M G price) t / K = j)
  rw [Finset.card_range] at h
  exact_mod_cast h

/-- The target prediction is zero after the scoring horizon. -/
def realGroupPredict (T K M : ℕ) (G : ℝ) (price : ℕ → ℝ) : LocalMovement.Policy :=
  fun v j ↦ if j ≤ T then scalar_group_policy T (realGroupMass T K M G price) v j else 0

private theorem realGroupPredict_causal (T K M : ℕ) (G : ℝ) (price : ℕ → ℝ) :
    LocalMovement.Causal (realGroupPredict T K M G price) := by
  have A := scalar_group_guarantee T (realGroupMass T K M G price)
    (fun j ↦ (realGroupMass_bounds T K M G price j).1)
    (fun j ↦ (realGroupMass_bounds T K M G price j).2)
  intro v w j h
  by_cases hj : j ≤ T
  · simpa only [realGroupPredict, if_pos hj] using A.1 v w j h
  · simp [realGroupPredict, hj]

/-- References for the concrete original-round interpolation. -/
def realReferences (T K M : ℕ) (G : ℝ) (price g : ℕ → ℝ) : ℕ → ℝ :=
  SimultaneousInterpolation.reference T K (SimultaneousPartition.lightEnd T M G price)
    (SimultaneousPartition.lightRound T M G price) 0 (realGroupPredict T K M G price)
    (fun t ↦ g t / G)

/-- The original-round scalar policy, using price-determined light blocks. -/
def simultaneous_scalar_policy (T K M : ℕ) (G : ℝ) (price : ℕ → ℝ) : LocalMovement.Policy :=
  fun g t ↦ SimultaneousInterpolation.action K (SimultaneousPartition.lightEnd T M G price)
    (realReferences T K M G price g) t

theorem simultaneous_scalar_causal (T K M : ℕ) (G : ℝ) (price : ℕ → ℝ) :
    LocalMovement.Causal (simultaneous_scalar_policy T K M G price) := by
  intro g g' t hagree
  exact SimultaneousInterpolation.action_causal T K (SimultaneousPartition.lightEnd T M G price)
    (SimultaneousPartition.lightRound T M G price) 0 (realGroupPredict T K M G price)
    (realGroupPredict_causal T K M G price) (fun s ↦ g s / G) (fun s ↦ g' s / G) t
    (fun s hs ↦ by change g s / G = g' s / G; rw [hagree s hs])

theorem realReferences_feasible (T K M : ℕ) {G : ℝ} (hG : 0 < G) (price g : ℕ → ℝ)
    (hg : ∀ t < T, |g t| ≤ G) (j : ℕ) : |realReferences T K M G price g j| ≤ 1 := by
  let W := realGroupMass T K M G price
  let v := fun i ↦ ∑ s ∈ SimultaneousInterpolation.groupRounds T K
    (SimultaneousPartition.lightEnd T M G price) (SimultaneousPartition.lightRound T M G price) i,
    g s / G
  have hv (i : ℕ) : |v i| ≤ W i := by
    calc
      _ ≤ ∑ s ∈ SimultaneousInterpolation.groupRounds T K
          (SimultaneousPartition.lightEnd T M G price)
          (SimultaneousPartition.lightRound T M G price) i, |g s / G| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ SimultaneousInterpolation.groupRounds T K
          (SimultaneousPartition.lightEnd T M G price)
          (SimultaneousPartition.lightRound T M G price) i, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have ht := mem_range.mp (mem_filter.mp hs).1
        rw [abs_div, abs_of_pos hG, div_le_one hG]
        exact hg s ht
      _ = _ := by simp [W, realGroupMass]
  cases j with
  | zero => simp [realReferences, SimultaneousInterpolation.reference]
  | succ j =>
      change |realGroupPredict T K M G price v j| ≤ 1
      by_cases hj : j ≤ T
      · simp only [realGroupPredict, if_pos hj]
        exact ((scalar_group_guarantee T W
          (fun i ↦ (realGroupMass_bounds T K M G price i).1)
          (fun i ↦ (realGroupMass_bounds T K M G price i).2)).2 v (fun i _ ↦ hv i)).1 j hj
      · simp [realGroupPredict, hj]

theorem simultaneous_scalar_feasible (T K M : ℕ) (hK : 0 < K) {G : ℝ} (hG : 0 < G)
    (price g : ℕ → ℝ) (hg : ∀ t < T, |g t| ≤ G) (t : ℕ) :
    |simultaneous_scalar_policy T K M G price g t| ≤ 1 := by
  exact abs_le.mpr (SimultaneousInterpolation.action_mem hK
    (SimultaneousPartition.lightEnd T M G price) (convex_Icc (-1 : ℝ) 1)
    (fun j ↦ abs_le.mp (realReferences_feasible T K M hG price g hg j)) t)

theorem simultaneous_scalar_edge_cap (T K M : ℕ) (hK : 0 < K) {G : ℝ} (hG : 0 < G)
    (price g : ℕ → ℝ) (hg : ∀ t < T, |g t| ≤ G) {t : ℕ} (ht : t + 1 < T)
    (hprice : 0 ≤ price (t + 1)) :
    price (t + 1) * |simultaneous_scalar_policy T K M G price g (t + 1) -
      simultaneous_scalar_policy T K M G price g t| ≤ (G * M) * 2 / (K : ℝ) := by
  have hd (j : ℕ) : ‖realReferences T K M G price g (j + 1) -
      realReferences T K M G price g j‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    have h₁ := realReferences_feasible T K M hG price g hg (j + 1)
    have h₂ := realReferences_feasible T K M hG price g hg j
    exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
  simpa only [Real.norm_eq_abs, simultaneous_scalar_policy] using
    (SimultaneousInterpolation.action_edge_cost_le hK
      (SimultaneousPartition.lightEnd T M G price) (realReferences T K M G price g) t
      hprice (mul_nonneg hG.le (Nat.cast_nonneg M)) (by norm_num : (0 : ℝ) ≤ 2)
      (SimultaneousPartition.outgoing_price_le_light_cap hG.le ht) hd)

#print axioms simultaneous_scalar_causal
#print axioms simultaneous_scalar_feasible
#print axioms simultaneous_scalar_edge_cap

end
end MovementRegret.SimultaneousScalarGroups
