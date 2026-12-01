import SharpLowerBenchmark

/-!
# The randomized lower bound with a fresh-start minimax benchmark

A score is the expectation of the supremum of regret over all fixed comparators.
A strategy earns a ceiling when it bounds that score for every fixed admissible
loss sequence and integrable run of the supporting-gradient oracle. The value is
the infimum of all achievable ceilings. Time is reindexed from zero on each window.
-/

namespace CSC2421.SharpLowerGame

open Finset MeasureTheory CSC2421.PriceTiming CSC2421.SharpLowerRandomized
open CSC2421.SharpLowerBenchmark
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def transcript (A : Policy Ω) (g : Ω → ℕ → ℝ) (ω : Ω) (t : ℕ) : ℝ :=
  A.play t (fun i ↦ g ω i.val) ω

def regret (n : ℕ) (p : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  (∑ t ∈ range n, (f t (x t) - f t u)) +
    ∑ t ∈ Ioc 0 (n-1), p t * |x t - x (t-1)|

def best (n : ℕ) (p : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x : ℕ → ℝ) :=
  sSup ((fun u ↦ regret n p f x u) '' Set.Icc (-1) 1)

/-- Losses are fixed before the seed. Every feasible point has a bounded supporting slope. -/
def admissible (n : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ t < n, ∀ x : ℝ, |x| ≤ 1 → ∃ h : ℝ, |h| ≤ 1 ∧
    ∀ u : ℝ, |u| ≤ 1 → f t x - f t u ≤ h * (x-u)

/-- Runs are quantified over all choices of a valid subgradient at the realized actions. -/
def supports (n : ℕ) (f : ℕ → ℝ → ℝ) (A : Policy Ω) (g : Ω → ℕ → ℝ) : Prop :=
  ∀ ω t, |g ω t| ≤ 1 ∧ (t < n → ∀ u : ℝ, |u| ≤ 1 →
    f t (transcript A g ω t) - f t u ≤ g ω t * (transcript A g ω t-u))

def achievable (n : ℕ) (p : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ A : Policy Ω, ∀ f g, admissible n f → supports n f A g →
    Integrable (fun ω ↦ best n p f (transcript A g ω)) μ →
    (∫ ω, best n p f (transcript A g ω) ∂μ) ≤ c

def value (n : ℕ) (p : ℕ → ℝ) : ℝ := sInf {c | achievable μ n p c}

private theorem best_le {n : ℕ} {p x : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {c : ℝ}
    (hu : ∀ u : ℝ, |u| ≤ 1 → regret n p f x u ≤ c) : best n p f x ≤ c := by
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, by norm_num⟩
  · rintro y ⟨u, hu', rfl⟩
    exact hu u (abs_le.mpr hu')

private theorem zero_best {n : ℕ} (p x : ℕ → ℝ) :
    best n p (fun _ _ ↦ 0) x = ∑ t ∈ Ioc 0 (n-1), p t * |x t-x (t-1)| := by
  unfold best
  have him : ((fun u ↦ regret n p (fun _ _ ↦ 0) x u) '' Set.Icc (-1) 1) =
      {∑ t ∈ Ioc 0 (n-1), p t * |x t-x (t-1)|} := by
    ext z
    constructor
    · rintro ⟨u, _, rfl⟩
      simp [regret]
    · rintro rfl
      exact ⟨0, by norm_num, by simp [regret]⟩
  rw [him, csSup_singleton]

private theorem value_le {n : ℕ} {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) {c : ℝ}
    (hc : achievable μ n p c) : value μ n p ≤ c := by
  unfold value
  apply csInf_le (s := {c | achievable μ n p c}) _ hc
  refine ⟨0, ?_⟩
  rintro d ⟨A, hA⟩
  let g : Ω → ℕ → ℝ := fun _ _ ↦ 0
  let f : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  have hi (t : ℕ) : Integrable (fun ω ↦ transcript A g ω t) μ := by
    change Integrable (A.play t (fun _ ↦ 0)) μ
    exact (integrable_const (1:ℝ)).mono' (A.measurable t (fun _ ↦ 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using A.feasible t _ ω)
  have he (ω : Ω) : best n p f (transcript A g ω) =
      ∑ t ∈ Ioc 0 (n-1), p t * |transcript A g ω t - transcript A g ω (t-1)| := zero_best p _
  have his : Integrable (fun ω ↦ best n p f (transcript A g ω)) μ := by
    simp_rw [he]
    exact integrable_finset_sum _ fun t _ ↦ ((hi t).sub (hi (t-1))).abs.const_mul (p t)
  have ha : admissible n f := by
    intro t _ x _
    exact ⟨0, by norm_num, fun u _ ↦ by simp [f]⟩
  have hk : supports n f A g := fun _ _ ↦ ⟨by simp [g], fun _ u _ ↦ by simp [f,g]⟩
  refine (integral_nonneg (fun ω ↦ ?_)).trans (hA f g ha hk his)
  rw [he ω]
  exact sum_nonneg fun t _ ↦ mul_nonneg (hp t) (abs_nonneg _)

private def zeroPolicy : Policy Ω :=
  ⟨fun _ _ _ ↦ 0, fun _ _ ↦ measurable_const, fun _ _ _ ↦ by norm_num⟩

private def freshPolicy (q m : ℕ) : Policy Ω where
  play t h _ := action (fun i ↦ if hi : i<t then h ⟨i,hi⟩ else 0) q m t
  measurable _ _ := measurable_const
  feasible _ _ _ := action_feasible _ _ _ _

private theorem fresh_play (q m : ℕ) (g : Ω → ℕ → ℝ) (ω : Ω) (t : ℕ) :
    transcript (freshPolicy q m) g ω t = action (g ω) q m t := by
  apply action_causal
  intro i hi
  simp [hi]

theorem fresh_pair_value (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) : value μ 2 p ≤ 4 := by
  apply value_le μ hp
  refine ⟨zeroPolicy, ?_⟩
  intro f g _ hs hi
  have h (ω : Ω) : best 2 p f (transcript zeroPolicy g ω) ≤ 4 := by
    apply best_le
    intro u hu
    have h0 := (hs ω 0).2 (by decide) u hu
    have h1 := (hs ω 1).2 (by decide) u hu
    change _ ≤ g ω 0 * (0-u) at h0
    change _ ≤ g ω 1 * (0-u) at h1
    have hh := pair_ceiling (hs ω 0).1 (hs ω 1).1 hu h0 h1
    simp [regret, transcript, zeroPolicy, sum_range_succ]
    dsimp [transcript, zeroPolicy] at hh
    linarith
  simpa using integral_mono hi (integrable_const (4:ℝ)) h

def paddedPrice (m N t : ℕ) : ℝ := if t<N then twoTierPrice m t else 0

theorem price_nonneg (m N t : ℕ) : 0 ≤ paddedPrice m N t := by
  unfold paddedPrice twoTierPrice
  split_ifs <;> positivity

theorem fresh_prefix_value {q m : ℕ} (hq : 0<q) (hm : 0<m) :
    value μ (q^2*m) (paddedPrice m (q^2*m)) ≤ 4*(m:ℝ)*q := by
  apply value_le μ (price_nonneg _ _)
  refine ⟨freshPolicy q m, ?_⟩
  intro f g _ hs hi
  have h (ω : Ω) : best (q^2*m) (paddedPrice m (q^2*m)) f
      (transcript (freshPolicy q m) g ω) ≤ 4*(m:ℝ)*q := by
    apply best_le
    intro u hu
    simp only [regret, fresh_play]
    have hm' := full_ceiling (g := g ω) hq hm (fun t ↦ (hs ω t).1) hu
      (lossGap := fun t ↦ f t (action (g ω) q m t)-f t u)
      (fun t ht ↦ by simpa only [fresh_play] using (hs ω t).2 ht u hu)
    convert hm' using 2
    apply sum_congr rfl
    intro t ht
    have htt := mem_Ioc.mp ht
    have ht' : t < q^2*m := by omega
    simp [paddedPrice, ht']
  simpa using integral_mono hi (integrable_const (4*(m:ℝ)*q)) h

/-- The same endpoint minimizes every loss on all windows of a fixed-sign sequence. -/
theorem best_at_endpoint (p x : ℕ → ℝ) (n : ℕ) (b : Bool) :
    best n p (fun _ y ↦ slope b * y) x =
      regret n p (fun _ y ↦ slope b * y) x (-slope b) := by
  let f := fun (_ : ℕ) (y : ℝ) ↦ slope b * y
  have hmax (u : ℝ) (hu : |u| ≤ 1) : regret n p f x u ≤ regret n p f x (-slope b) := by
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    exact sub_le_sub_left (endpoint_minimizes b hu) _
  apply le_antisymm (best_le hmax)
  apply le_csSup
  · refine ⟨regret n p f x (-slope b), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmax u (abs_le.mpr hu)
  · exact ⟨-slope b, by cases b <;> norm_num [SharpLowerRandomized.slope], rfl⟩

theorem prefix_best (m N : ℕ) (A : Policy Ω) (b : Bool) (ω : Ω) :
    best N (paddedPrice m N) (fun _ y ↦ slope b * y) (fun t ↦ position A b t ω) =
      prefixRegret A b m N ω := by
  rw [best_at_endpoint]
  unfold regret prefixRegret fullScore
  congr 1
  · apply sum_congr rfl
    intro t _
    exact (gap_eq_loss_difference A b t ω).symm
  · apply sum_congr rfl
    intro t ht
    have := mem_Ioc.mp ht
    have ht' : t<N := by omega
    simp [paddedPrice,ht',move]

theorem pair_best (m N t : ℕ) (ht : t ∈ Ioc 0 (N-1))
    (A : Policy Ω) (b : Bool) (ω : Ω) :
    best 2 (fun j ↦ paddedPrice m N (t-1+j)) (fun _ y ↦ slope b * y)
      (fun j ↦ position A b (t-1+j) ω) = pairRegret A b m t ω := by
  rw [best_at_endpoint]
  have ht' := mem_Ioc.mp ht
  have hsum : t-1+1 = t := by omega
  have hin : t < N := by omega
  have hc : Ioc 0 (2-1 : ℕ) = {1} := by decide
  simp only [regret, sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, hc,
    sum_singleton, Nat.reduceSub, hsum, paddedPrice, if_pos hin, pairRegret, pairScore,
    gap_eq_loss_difference, move]

/-- For every horizon at least 64, the same announced schedule works for all policies.
After a policy is fixed, one fixed loss sign and one fixed pair or prefix witness a factor
at least T^(1/5)/52 against the corresponding fresh-start minimax value. All witness
rounds lie in the prefix, so later fees and losses may be zero. -/
theorem randomized_lower {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (T : ℕ) (hT : 64 ≤ T) :
    ∃ q : ℕ, 2 ≤ q ∧
    let m := 2*q^3
    let N := q^2*m
    N ≤ T ∧ ∀ A : Policy Ω, ∃ b : Bool,
      (∃ t ∈ Ioc 0 (N-1), (T:ℝ)^(1/5:ℝ)/52 *
        value ν 2 (fun j ↦ paddedPrice m N (t-1+j)) < ∫ ω, pairRegret A b m t ω ∂μ) ∨
      (T:ℝ)^(1/5:ℝ)/52 * value ν N (paddedPrice m N) <
        ∫ ω, prefixRegret A b m N ω ∂μ := by
  obtain ⟨q, hq, hfits, hscale⟩ := padded_horizon T hT
  refine ⟨q, hq, ?_⟩
  dsimp only
  refine ⟨by simpa only [horizon_fifth_power] using hfits, ?_⟩
  intro A
  obtain ⟨b,hb⟩ := hard_witness μ q hq A
  refine ⟨b, ?_⟩
  have hc : (T:ℝ)^(1/5:ℝ)/52 ≤ (q:ℝ)/13 := by linarith
  have hnon : 0 ≤ (T:ℝ)^(1/5:ℝ)/52 := by positivity
  rcases hb with ⟨t,ht,hp⟩ | hf
  · left
    refine ⟨t, ht, lt_of_le_of_lt ?_ hp⟩
    calc
      _ ≤ ((T:ℝ)^(1/5:ℝ)/52)*4 :=
        mul_le_mul_of_nonneg_left (fresh_pair_value ν _ (fun j ↦ price_nonneg _ _ _)) hnon
      _ ≤ _ := by linarith
  · right
    apply lt_of_le_of_lt _ hf
    have hqp : 0 < q := by omega
    have hh : 0 < 2*q^3 := by positivity
    have hc' := fresh_prefix_value ν (q := q) (m := 2*q^3) (by omega) hh
    exact (mul_le_mul_of_nonneg_left hc' hnon).trans
      ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (mul_comm _ _))

/-- The announced schedule is chosen first, then the policy. One fixed admissible
linear loss sequence and one fixed nonempty interval force the fifth-root multiplier.
Both sides use the original round-indexed regret, including precisely internal edges. -/
theorem lower_bound {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (T : ℕ) (hT : 64 ≤ T) :
    ∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧ ∀ A : Policy Ω, ∃ b : Bool, ∃ a n : ℕ,
      0 < n ∧ a+n ≤ T ∧ admissible T (fun _ y ↦ slope b*y) ∧
      (T:ℝ)^(1/5:ℝ)/52 * value ν n (fun j ↦ p (a+j)) <
        ∫ ω, best n (fun j ↦ p (a+j)) (fun _ y ↦ slope b*y)
          (fun j ↦ position A b (a+j) ω) ∂μ := by
  obtain ⟨q,hq,hN,hA⟩ := randomized_lower μ ν T hT
  let m := 2*q^3
  let N := q^2*m
  refine ⟨paddedPrice m N, price_nonneg _ _, ?_⟩
  intro A
  obtain ⟨b,hb⟩ := hA A
  have had : admissible T (fun _ y ↦ slope b*y) := by
    intro t _ x _
    refine ⟨slope b, by cases b <;> norm_num [SharpLowerRandomized.slope], fun u _ ↦ ?_⟩
    rw [mul_sub]
  refine ⟨b, ?_⟩
  rcases hb with ⟨t,ht,hp⟩ | hf
  · refine ⟨t-1, 2, by decide, ?_, had, ?_⟩
    · have := mem_Ioc.mp ht
      omega
    · change _ < ∫ ω, best 2 _ _ _ ∂μ
      simpa only [pair_best m N t ht A b] using hp
  · have hqp : 0<q := by omega
    have hnp : 0 < N := by dsimp [N,m]; positivity
    refine ⟨0, N, hnp, by simpa [N,m] using hN, had, ?_⟩
    simp only [Nat.zero_add, prefix_best]
    exact hf

end
end CSC2421.SharpLowerGame
