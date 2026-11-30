import Mathlib

/-!
# Interpolation on groups of light blocks

The two reference actions fix the entire interpolation before the group gradients
are observed. The denominator stays fixed for a shorter final group.
-/

open Finset
open scoped BigOperators InnerProductSpace

namespace MovementRegret.SimultaneousInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action at a slot, with endpoints at slots zero and `K`. -/
noncomputable def interpolate (K i : ℕ) (x y : E) : E :=
  (1 - (i : ℝ) / K) • x + ((i : ℝ) / K) • y

@[simp] theorem interpolate_zero (K : ℕ) (x y : E) : interpolate K 0 x y = x := by
  simp [interpolate]

@[simp] theorem interpolate_end {K : ℕ} (hK : 0 < K) (x y : E) :
    interpolate K K x y = y := by
  have h : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [interpolate, h]

/-- Convexity keeps every interpolation slot feasible, including a partial final group. -/
theorem interpolate_mem {K i : ℕ} (hK : 0 < K) (hi : i ≤ K)
    {X : Set E} (hX : Convex ℝ X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    interpolate K i x y ∈ X := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hir : (i : ℝ) ≤ K := by exact_mod_cast hi
  have ha : (i : ℝ) / K ≤ 1 := (div_le_one hk).2 hir
  exact hX hx hy (sub_nonneg.mpr ha) (by positivity) (sub_add_cancel 1 _)

/-- Each successive pair is separated by one fixed share of the reference displacement. -/
theorem interpolate_succ_sub (K i : ℕ) (x y : E) :
    interpolate K (i + 1) x y - interpolate K i x y =
      (1 / (K : ℝ)) • (y - x) := by
  push_cast [interpolate]
  module

theorem interpolate_step_norm (K i : ℕ) (x y : E) :
    ‖interpolate K (i + 1) x y - interpolate K i x y‖ =
      ‖y - x‖ / (K : ℝ) := by
  rw [interpolate_succ_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  ring

/-- A nonnegative edge price at most `M` makes the weighted step at most `MD/K`. -/
theorem interpolate_edge_cost_le {K : ℕ} (hK : 0 < K) (i : ℕ) {x y : E}
    {price M D : ℝ} (hprice : 0 ≤ price) (hM : price ≤ M) (hD : ‖y - x‖ ≤ D) :
    price * ‖interpolate K (i + 1) x y - interpolate K i x y‖ ≤
      M * D / (K : ℝ) := by
  rw [interpolate_step_norm, ← mul_div_assoc]
  have hm : 0 ≤ M := hprice.trans hM
  exact div_le_div_of_nonneg_right
    (mul_le_mul hM hD (norm_nonneg _) hm) (by positivity)

theorem interpolate_sub_target_norm_le {K i : ℕ} (hK : 0 < K) (hi : i ≤ K)
    (x y : E) : ‖interpolate K i x y - y‖ ≤ ‖y - x‖ := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hir : (i : ℝ) ≤ K := by exact_mod_cast hi
  have hfrac : 0 ≤ (i : ℝ) / K := by positivity
  have hone : (i : ℝ) / K ≤ 1 := (div_le_one hk).2 hir
  have heq : interpolate K i x y - y = (1 - (i : ℝ) / K) • (x - y) := by
    unfold interpolate
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hone), norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- A group of `n ≤ K` light blocks earns its aggregate linear score at the target action,
plus at most twice the total block length times the reference displacement. Prices are those
of the outgoing moves attributable to the group. An unscored terminal move has price zero. -/
theorem group_regret_le {K n : ℕ} (hK : 0 < K) (hn : n ≤ K)
    (x y u : E) (g : ℕ → E) (price weight : ℕ → ℝ)
    (hg : ∀ i < n, ‖g i‖ ≤ weight i)
    (hp0 : ∀ i < n, 0 ≤ price i) (hp : ∀ i < n, price i ≤ weight i) :
    (∑ i ∈ range n,
      (⟪g i, interpolate K i x y - u⟫_ℝ +
        price i * ‖interpolate K (i + 1) x y - interpolate K i x y‖)) ≤
      ⟪(∑ i ∈ range n, g i), y - u⟫_ℝ + 2 * (∑ i ∈ range n, weight i) * ‖y - x‖ := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  calc
    _ ≤ ∑ i ∈ range n, (⟪g i, y - u⟫_ℝ + 2 * weight i * ‖y - x‖) := by
      apply sum_le_sum
      intro i hi
      have hin := mem_range.mp hi
      have hnorm := interpolate_sub_target_norm_le hK (hin.le.trans hn) x y
      have hscore : ⟪g i, interpolate K i x y - u⟫_ℝ ≤
          ⟪g i, y - u⟫_ℝ + weight i * ‖y - x‖ := by
        have hinner := real_inner_le_norm (g i) (interpolate K i x y - y)
        have hmul := mul_le_mul (hg i hin) hnorm (norm_nonneg _)
          ((norm_nonneg _).trans (hg i hin))
        simp only [inner_sub_right] at hinner ⊢
        linarith only [hinner, hmul]
      have hmove : price i * ‖interpolate K (i + 1) x y - interpolate K i x y‖ ≤
          weight i * ‖y - x‖ := by
        calc
          _ ≤ weight i * ‖y - x‖ / (K : ℝ) :=
            interpolate_edge_cost_le hK i (hp0 i hin) (hp i hin) le_rfl
          _ ≤ _ := div_le_self
            (mul_nonneg ((norm_nonneg _).trans (hg i hin)) (norm_nonneg _)) hk
      linarith only [hscore, hmove]
    _ = _ := by rw [sum_add_distrib, sum_inner, ← sum_mul, ← mul_sum]

/-- Interpolate by the number of completed light blocks and advance the endpoints
when every slot of a group has been played. -/
noncomputable def groupedInterp (K count : ℕ) (z : ℕ → E) : E :=
  interpolate K (count % K) (z (count / K)) (z (count / K + 1))

theorem groupedInterp_succ {K : ℕ} (hK : 0 < K) (n : ℕ) (z : ℕ → E) :
    groupedInterp K (n + 1) z =
      interpolate K (n % K + 1) (z (n / K)) (z (n / K + 1)) := by
  have hsplit : n + 1 = K * (n / K) + (n % K + 1) := by
    rw [← Nat.add_assoc, Nat.div_add_mod]
  have hdiv : (n + 1) / K = n / K + (n % K + 1) / K := by
    calc
      _ = (K * (n / K) + (n % K + 1)) / K := congrArg (· / K) hsplit
      _ = _ := Nat.mul_add_div hK _ _
  have hmod : (n + 1) % K = (n % K + 1) % K := (Nat.mod_add_mod n K 1).symm
  by_cases h : n % K + 1 < K
  · simp [groupedInterp, hdiv, hmod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · have heq : n % K + 1 = K := by have := Nat.mod_lt n hK; omega
    simp [groupedInterp, hdiv, hmod, heq, Nat.div_self hK, interpolate_end hK]

/-- The schedule marks the round ending each light block, so this count changes only
on its outgoing edge. -/
def lightCount (lightEnd : ℕ → Bool) (t : ℕ) : ℕ :=
  ((range t).filter fun k ↦ lightEnd k = true).card

theorem lightCount_mono (lightEnd : ℕ → Bool) : Monotone (lightCount lightEnd) := by
  intro a b hab
  apply card_le_card
  exact filter_subset_filter _ (range_mono hab)

theorem lightCount_succ (lightEnd : ℕ → Bool) (t : ℕ) :
    lightCount lightEnd (t + 1) = lightCount lightEnd t + if lightEnd t then 1 else 0 := by
  cases ht : lightEnd t <;> simp [lightCount, range_succ, filter_insert, ht]

/-- The original-round policy induced by a sequence of reference predictions. -/
noncomputable def action (K : ℕ) (lightEnd : ℕ → Bool) (z : ℕ → E) (t : ℕ) : E :=
  groupedInterp K (lightCount lightEnd t) z

theorem action_mem {K : ℕ} (hK : 0 < K) (lightEnd : ℕ → Bool) {z : ℕ → E}
    {X : Set E} (hX : Convex ℝ X) (hz : ∀ j, z j ∈ X) (t : ℕ) :
    action K lightEnd z t ∈ X :=
  interpolate_mem hK (Nat.mod_lt _ hK).le hX (hz _) (hz _)

theorem action_step_eq {K : ℕ} (hK : 0 < K) (lightEnd : ℕ → Bool) (z : ℕ → E)
    (t : ℕ) :
    action K lightEnd z (t + 1) - action K lightEnd z t =
      if lightEnd t then
        (1 / (K : ℝ)) • (z (lightCount lightEnd t / K + 1) - z (lightCount lightEnd t / K))
      else 0 := by
  cases ht : lightEnd t
  · simp [action, lightCount_succ, ht]
  · simp only [action, lightCount_succ, ht, if_true]
    rw [groupedInterp_succ hK, groupedInterp, interpolate_succ_sub]

/-- On non-light edges the action is held. On a light edge its movement charge is at most
`MD/K`, for a price cap `M` on such edges and a diameter bound `D`. -/
theorem action_edge_cost_le {K : ℕ} (hK : 0 < K) (lightEnd : ℕ → Bool) (z : ℕ → E)
    (t : ℕ) {price M D : ℝ} (hp : 0 ≤ price) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hprice : lightEnd t = true → price ≤ M)
    (hdiam : ∀ j, ‖z (j + 1) - z j‖ ≤ D) :
    price * ‖action K lightEnd z (t + 1) - action K lightEnd z t‖ ≤ M * D / (K : ℝ) := by
  cases ht : lightEnd t
  · simpa [action_step_eq hK, ht] using
      (show 0 ≤ M * D / (K : ℝ) by positivity)
  · have hstep := action_step_eq hK lightEnd z t
    simp only [ht, if_true] at hstep
    rw [hstep, ← interpolate_succ_sub K 0]
    exact interpolate_edge_cost_le hK 0 hp (hprice ht) (hdiam _)

/-- Original loss rounds assigned to a macro group. The schedule flags the rounds whose
gradients are included, independently of the observed gradient stream. -/
def groupRounds (T K : ℕ) (lightEnd lightRound : ℕ → Bool) (j : ℕ) : Finset ℕ :=
  (range T).filter fun t ↦ lightRound t = true ∧ lightCount lightEnd t / K = j

/-- Every gradient from an earlier macro group is available before the current action. -/
theorem groupRounds_before {T K j t s : ℕ} (lightEnd lightRound : ℕ → Bool)
    (hs : s ∈ groupRounds T K lightEnd lightRound j)
    (hj : j < lightCount lightEnd t / K) : s < t := by
  have hj' := (mem_filter.mp hs).2.2
  by_contra! h
  have hmono : lightCount lightEnd t / K ≤ lightCount lightEnd s / K :=
    Nat.div_le_div_right (lightCount_mono lightEnd h)
  omega

/-- The reference at index zero is fixed. Reference `j + 1` is the virtual prediction at
group `j` on the stream of aggregate group gradients. -/
noncomputable def reference (T K : ℕ) (lightEnd lightRound : ℕ → Bool) (z₀ : E)
    (predict : (ℕ → E) → ℕ → E) (g : ℕ → E) : ℕ → E
  | 0 => z₀
  | j + 1 => predict (fun i ↦ ∑ s ∈ groupRounds T K lightEnd lightRound i, g s) j

/-- If macro predictions use only previous group gradients, the interpolated policy
uses only original gradients revealed strictly before its current action. -/
theorem action_causal (T K : ℕ) (lightEnd lightRound : ℕ → Bool) (z₀ : E)
    (predict : (ℕ → E) → ℕ → E)
    (hcausal : ∀ (v w : ℕ → E) j, (∀ i < j, v i = w i) → predict v j = predict w j)
    (g g' : ℕ → E) (t : ℕ) (h : ∀ s < t, g s = g' s) :
    action K lightEnd (reference T K lightEnd lightRound z₀ predict g) t =
      action K lightEnd (reference T K lightEnd lightRound z₀ predict g') t := by
  have hpred : ∀ j ≤ lightCount lightEnd t / K,
      reference T K lightEnd lightRound z₀ predict g (j + 1) =
        reference T K lightEnd lightRound z₀ predict g' (j + 1) := by
    intro j hj
    apply hcausal
    intro i hi
    apply sum_congr rfl
    intro s hs
    exact h s (groupRounds_before _ _ hs (hi.trans_le hj))
  have hx :
      reference T K lightEnd lightRound z₀ predict g (lightCount lightEnd t / K) =
        reference T K lightEnd lightRound z₀ predict g' (lightCount lightEnd t / K) := by
    generalize hq : lightCount lightEnd t / K = q
    cases q with
    | zero => rfl
    | succ j => exact hpred j (by omega)
  unfold action groupedInterp
  rw [hx, hpred _ le_rfl]

/-- The full original-round score on a group is bounded by the virtual linear score and
twice the group weight times the reference displacement. The scored moves can exclude any
outgoing edges that fall outside the interval or horizon. -/
theorem original_group_regret_le {K j : ℕ} (hK : 0 < K) (lightEnd : ℕ → Bool)
    (loss roundsMoving : Finset ℕ) (z g : ℕ → E) (u : E) (price : ℕ → ℝ) (W : ℝ)
    (hLoss : ∀ t ∈ loss, lightCount lightEnd t / K = j)
    (hMove : ∀ t ∈ roundsMoving, lightEnd t = true ∧ lightCount lightEnd t / K = j)
    (hPrice : ∀ t ∈ roundsMoving, 0 ≤ price t)
    (hWeight : ∑ t ∈ loss, ‖g t‖ ≤ W)
    (hPriceWeight : ∑ t ∈ roundsMoving, price t ≤ W) :
    (∑ t ∈ loss, ⟪g t, action K lightEnd z t - u⟫_ℝ) +
      (∑ t ∈ roundsMoving, price t * ‖action K lightEnd z (t + 1) - action K lightEnd z t‖) ≤
      ⟪(∑ t ∈ loss, g t), z (j + 1) - u⟫_ℝ + 2 * W * ‖z (j + 1) - z j‖ := by
  let gap := ‖z (j + 1) - z j‖
  have hgap : 0 ≤ gap := norm_nonneg _
  have hone : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hdiag : (∑ t ∈ loss, ⟪g t, action K lightEnd z t - u⟫_ℝ) ≤
      ⟪(∑ t ∈ loss, g t), z (j + 1) - u⟫_ℝ + W * gap := by
    calc
      _ ≤ ∑ t ∈ loss, (⟪g t, z (j + 1) - u⟫_ℝ + ‖g t‖ * gap) := by
        apply sum_le_sum
        intro t ht
        have hbound : ‖action K lightEnd z t - z (j + 1)‖ ≤ gap := by
          unfold action groupedInterp
          rw [hLoss t ht]
          exact interpolate_sub_target_norm_le hK (Nat.mod_lt _ hK).le _ _
        have hinner := real_inner_le_norm (g t) (action K lightEnd z t - z (j + 1))
        have hmul := mul_le_mul_of_nonneg_left hbound (norm_nonneg (g t))
        simp only [inner_sub_right] at hinner ⊢
        linarith only [hinner, hmul]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_inner, ← sum_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hWeight hgap) _
  have hmotion : (∑ t ∈ roundsMoving,
      price t * ‖action K lightEnd z (t + 1) - action K lightEnd z t‖) ≤ W * gap := by
    calc
      _ ≤ ∑ t ∈ roundsMoving, price t * gap := by
        apply sum_le_sum
        intro t ht
        have hstep := action_step_eq hK lightEnd z t
        simp only [(hMove t ht).1, if_true, (hMove t ht).2] at hstep
        rw [hstep, ← interpolate_succ_sub K 0, interpolate_step_norm]
        exact mul_le_mul_of_nonneg_left (div_le_self hgap hone) (hPrice t ht)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hPriceWeight hgap
  change _ ≤ _ + 2 * W * gap
  linarith only [hdiag, hmotion]

/-- Each outgoing light transition is paid by a distinct source block contained in the
group. Their price mass is no more than `G` times the number of group loss rounds. -/
theorem attributable_price_sum_le (loss moving : Finset ℕ) (source : ℕ → Finset ℕ)
    (price : ℕ → ℝ) {G : ℝ} (hG : 0 ≤ G)
    (hdisjoint : (moving : Set ℕ).PairwiseDisjoint source)
    (hsub : ∀ t ∈ moving, source t ⊆ loss)
    (hprice : ∀ t ∈ moving, price t ≤ G * ((source t).card : ℝ)) :
    (∑ t ∈ moving, price t) ≤ G * (loss.card : ℝ) := by
  have hsubset : moving.biUnion source ⊆ loss := by
    intro t ht
    obtain ⟨s, hs, ht⟩ := mem_biUnion.mp ht
    exact hsub s hs ht
  have hcount : (∑ t ∈ moving, (source t).card) ≤ loss.card := by
    rw [← card_biUnion hdisjoint]
    exact card_le_card hsubset
  calc
    _ ≤ ∑ t ∈ moving, G * ((source t).card : ℝ) := sum_le_sum hprice
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hG

omit [InnerProductSpace ℝ E] in
/-- The virtual gradient is a sum of the original gradients in the group and has norm
at most `G` times the number of included rounds. -/
theorem group_gradient_norm_le (loss : Finset ℕ) (g : ℕ → E) (G : ℝ)
    (hg : ∀ t ∈ loss, ‖g t‖ ≤ G) :
    ‖∑ t ∈ loss, g t‖ ≤ G * (loss.card : ℝ) := by
  calc
    _ ≤ ∑ t ∈ loss, ‖g t‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ loss, G := sum_le_sum hg
    _ = _ := by simp [mul_comm]

end MovementRegret.SimultaneousInterpolation
