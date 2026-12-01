import SharpSeedValue
import SharpLowerGame

/-! Identify the lower bound's physical window with the same Euclidean fresh-start game
used for the upper theorem. The scalar specialization has E=ℝ, X=[-1,1] and G=1. -/

namespace CSC2421.SharpLowerCommon

open Finset MeasureTheory SharpLowerRandomized
noncomputable section
open scoped RealInnerProductSpace

abbrev X := Set.Icc (-1 : ℝ) 1

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private def oldPolicy (A : SharpFreshGameCore.Policy Ω ℝ X) : Policy Ω :=
  ⟨A.play, A.measurable, fun t h ω ↦ abs_le.mpr (A.feasible t h ω)⟩

private def commonPolicy (A : Policy Ω) : SharpFreshGameCore.Policy Ω ℝ X :=
  ⟨A.play, A.measurable, fun t h ω ↦ abs_le.mp (A.feasible t h ω)⟩

private theorem shifted_regret (a n : ℕ) (p : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x y : ℕ → ℝ)
    (hx : ∀ i < n, x (a+i) = y i) (u : ℝ) :
    SharpFreshGameCore.regret a (a+n) p f x u =
      SharpLowerGame.regret n (fun i ↦ p (a+i)) (fun i ↦ f (a+i)) y u := by
  unfold SharpFreshGameCore.regret SharpLowerGame.regret
  congr 1
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro i hi
    rw [hx i (mem_range.mp hi)]
  · have hi : Ioc 0 (n-1) = Ico 1 n := by ext i; simp; omega
    rw [hi, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    rw [show a+n-1-a = n-1 by omega]
    apply sum_congr rfl
    intro i hi
    have ht := mem_range.mp hi
    have hi₀ := hx i (by omega)
    have hi₁ := hx (i+1) (by omega)
    simp only [show 1+i=i+1 by omega, show a+i+1=a+(i+1) by omega, hi₀, hi₁,
      Nat.add_sub_cancel, Real.norm_eq_abs]

theorem shifted_best (a n : ℕ) (p : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (x y : ℕ → ℝ)
    (hx : ∀ i < n, x (a+i) = y i) :
    SharpFreshGameCore.best X a (a+n) p f x =
      SharpLowerGame.best n (fun i ↦ p (a+i)) (fun i ↦ f (a+i)) y := by
  unfold SharpFreshGameCore.best SharpLowerGame.best
  simp_rw [shifted_regret a n p f x y hx]

omit [IsProbabilityMeasure μ] in
private theorem achievable_shift (a n : ℕ) (p : ℕ → ℝ) {c : ℝ}
    (hc : SharpLowerGame.achievable μ n (fun i ↦ p (a+i)) c) :
    SharpFreshGameCore.achievable μ X 1 a (a+n) p c := by
  obtain ⟨A,hA⟩ := hc
  refine ⟨commonPolicy A, ?_⟩
  intro f g hf hg hi
  let localG := fun ω j ↦ if j<n then g ω (a+j) else 0
  let localF := fun i ↦ f (a+i)
  have hpath (ω : Ω) (i : ℕ) (hi : i<n) :
      SharpFreshGameCore.path (commonPolicy A) a g ω (a+i) =
      SharpLowerGame.transcript A localG ω i := by
    unfold SharpFreshGameCore.path SharpLowerGame.transcript
    let atRound := fun k : ℕ ↦ A.play k (fun j ↦ g ω (a+j.val)) ω
    change atRound (a+i-a) = A.play i (fun j ↦ localG ω j.val) ω
    rw [show a+i-a = i by omega]
    have hh : (fun j : Fin i ↦ g ω (a+j.val)) = (fun j : Fin i ↦ localG ω j.val) := by
      funext j
      simp only [localG, if_pos (lt_trans j.isLt hi)]
    exact congrArg (fun h : Fin i → ℝ ↦ A.play i h ω) hh
  have hs (ω : Ω) := shifted_best a n p f _ _ (hpath ω)
  have ha : SharpLowerGame.admissible n localF := by
    intro t ht x hx
    obtain ⟨g',hn,h⟩ := hf (a+t) (mem_Ico.mpr (by omega)) x (abs_le.mp hx)
    refine ⟨g', by simpa [Real.norm_eq_abs] using hn, fun u hu ↦ ?_⟩
    simpa [localF, RCLike.inner_apply', mul_comm] using h u (abs_le.mp hu)
  have hk : SharpLowerGame.supports n localF A localG := by
    intro ω t
    by_cases ht : t<n
    · have hh := hg ω (a+t) (mem_Ico.mpr (by omega))
      refine ⟨by simpa [localG, ht, Real.norm_eq_abs] using hh.1, fun _ u hu ↦ ?_⟩
      simpa [hpath ω t ht, localF,localG, ht, RCLike.inner_apply',mul_comm] using hh.2 u (abs_le.mp hu)
    · simp [localG, ht]
  simp_rw [hs] at hi ⊢
  exact hA localF localG ha hk hi

private def zeroPolicy : Policy Ω :=
  ⟨fun _ _ _ ↦ 0, fun _ _ ↦ measurable_const, fun _ _ _ ↦ by norm_num⟩

private theorem local_nonempty (n : ℕ) (p : ℕ → ℝ) :
    Set.Nonempty {c | SharpLowerGame.achievable μ n p c} := by
  refine ⟨n, zeroPolicy, ?_⟩
  intro f g _ hg hi
  have h (ω : Ω) : SharpLowerGame.best n p f (SharpLowerGame.transcript zeroPolicy g ω) ≤ n := by
    apply csSup_le
    · exact Set.Nonempty.image _ ⟨0, by norm_num⟩
    · rintro _ ⟨u,hu,rfl⟩
      simp only [SharpLowerGame.regret, SharpLowerGame.transcript,zeroPolicy,sub_self,abs_zero,
        mul_zero,sum_const_zero,add_zero]
      calc
        _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
          apply sum_le_sum
          intro i hi
          have hx := (hg ω i).2 (mem_range.mp hi) u (abs_le.mpr hu)
          apply hx.trans
          rw [show SharpLowerGame.transcript zeroPolicy g ω i=0 by rfl, zero_sub]
          exact (le_abs_self _).trans (by
            rw [abs_mul,abs_neg]
            simpa using mul_le_mul (hg ω i).1 (abs_le.mpr hu) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1))
        _ = _ := by simp
  simpa using integral_mono hi (integrable_const (n:ℝ)) h

private theorem common_nonneg (a n : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (0 : ℝ) ∈ lowerBounds {c | SharpFreshGameCore.achievable μ X 1 a (a+n) p c} := by
  rintro c ⟨A,hA⟩
  let g : Ω → ℕ → ℝ := fun _ _ ↦ 0
  let f : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let x := SharpFreshGameCore.path A a g
  let move := fun ω ↦ ∑ t ∈ Ico a (a+n-1), p (t+1) * ‖x ω (t+1) - x ω t‖
  have eqv (ω : Ω) : SharpFreshGameCore.best X a (a+n) p f (x ω) = move ω := by
    unfold SharpFreshGameCore.best
    have hset : (fun u ↦ SharpFreshGameCore.regret a (a+n) p f (x ω) u) '' X = {move ω} := by
      ext z
      constructor
      · rintro ⟨u,_,rfl⟩; simp [SharpFreshGameCore.regret, f, move]
      · rintro rfl; exact ⟨0,by norm_num [X],by simp [SharpFreshGameCore.regret, f, move]⟩
    rw [hset, csSup_singleton]
  have hx (t : ℕ) : Integrable (fun ω ↦ x ω t) μ := by
    change Integrable (A.play (t-a) (fun _ ↦ 0)) μ
    exact (integrable_const (1:ℝ)).mono' (A.measurable _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using abs_le.mpr (A.feasible (t-a) (fun _ ↦ 0) ω))
  have hint : Integrable (fun ω ↦ SharpFreshGameCore.best X a (a+n) p f (x ω)) μ := by
    simp_rw [eqv]
    exact integrable_finset_sum _ fun t _ ↦ ((hx (t+1)).sub (hx t)).norm.const_mul _
  have had : SharpFreshGameCore.admissible X 1 a (a+n) f := by
    intro t _ y _
    exact ⟨0, by norm_num, fun u _ ↦ by simp [f]⟩
  have hsup : SharpFreshGameCore.supports A 1 a (a+n) f g := by
    intro ω t _
    exact ⟨by simp [g], fun u _ ↦ by simp [g,f]⟩
  apply le_trans _ (hA f g had hsup hint)
  apply integral_nonneg
  intro ω
  change 0 ≤ SharpFreshGameCore.best X a (a+n) p f (x ω)
  rw [eqv]
  exact sum_nonneg fun i _ ↦ mul_nonneg (hp _) (norm_nonneg _)

/-- A ceiling on the shifted local scalar game is a ceiling on the physical window. -/
theorem value_shift (a n : ℕ) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    SharpFreshGameCore.value μ X 1 a (a+n) p ≤
      SharpLowerGame.value μ n (fun j ↦ p (a+j)) := by
  apply le_csInf (local_nonempty μ n _)
  intro c hc
  exact csInf_le ⟨0, common_nonneg μ a n p hp⟩ (achievable_shift μ a n p hc)

/-- The lower and upper guarantees use the same minimax-value function, physical fee schedule
and comparator supremum. A single fixed sign and a single nonempty physical window suffice. -/
theorem lower_bound {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (T : ℕ) (hT : 64 ≤ T) :
    ∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧ ∀ A : SharpFreshGameCore.Policy Ω ℝ X,
      ∃ b : Bool, ∃ a n : ℕ, 0<n ∧ a+n≤T ∧
        SharpFreshGameCore.admissible X 1 0 T (fun _ y ↦ slope b*y) ∧
        (T:ℝ)^(1/5:ℝ)/52 * SharpFreshGameCore.value ν X 1 a (a+n) p <
          ∫ ω, SharpFreshGameCore.best X a (a+n) p (fun _ y ↦ slope b*y)
            (fun t ↦ A.play t (fun _ ↦ slope b) ω) ∂μ := by
  obtain ⟨p,hp,hA⟩ := SharpLowerGame.lower_bound μ ν T hT
  refine ⟨p,hp,?_⟩
  intro A
  obtain ⟨b,a,n,hn,hT',had,hlt⟩ := hA (oldPolicy A)
  refine ⟨b,a,n,hn,hT',?_,?_⟩
  · intro i hi y hy
    obtain ⟨s,hs,hsu⟩ := had i (mem_Ico.mp hi).2 y (abs_le.mpr hy)
    exact ⟨s,by simpa [Real.norm_eq_abs] using hs, fun u hu ↦ by
      simpa [RCLike.inner_apply',mul_comm] using hsu u (abs_le.mpr hu)⟩
  · have he (ω : Ω) := shifted_best a n p (fun _ y ↦ slope b*y)
      (fun t ↦ A.play t (fun _ ↦ slope b) ω) (fun j ↦ position (oldPolicy A) b (a+j) ω)
      (fun _ _ ↦ rfl)
    simp_rw [he]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (value_shift ν a n p hp) (by positivity)) hlt

/-- The same lower bound when the benchmark may choose its own random seed space. -/
theorem lower_all_seeds (T : ℕ) (hT : 64 ≤ T) :
    ∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧ ∀ A : SharpFreshGameCore.Policy Ω ℝ X,
      ∃ b : Bool, ∃ a n : ℕ, 0<n ∧ a+n≤T ∧
        SharpFreshGameCore.admissible X 1 0 T (fun _ y ↦ slope b*y) ∧
        (T:ℝ)^(1/5:ℝ)/52 * SharpSeedValue.benchmark X 1 a (a+n) p <
          ∫ ω, SharpFreshGameCore.best X a (a+n) p (fun _ y ↦ slope b*y)
            (fun t ↦ A.play t (fun _ ↦ slope b) ω) ∂μ := by
  let s := SharpSeedValue.singleton
  obtain ⟨p,hp,ha⟩ := lower_bound μ s.measure T hT
  refine ⟨p,hp,?_⟩
  intro A
  obtain ⟨b,a,n,hn,hT',hf,h⟩ := ha A
  refine ⟨b,a,n,hn,hT',hf,lt_of_le_of_lt ?_ h⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply SharpSeedValue.benchmark_le (c:=0)
  intro seed
  have he := local_nonempty seed.measure n (fun i ↦ p (a+i))
  obtain ⟨c,hc⟩ := he
  apply le_csInf (show Set.Nonempty {r | SharpFreshGameCore.achievable seed.measure X 1 a (a+n) p r}
    from ⟨c,achievable_shift seed.measure a n p hc⟩)
  exact common_nonneg seed.measure a n p hp

private theorem benchmark_le_local (a n : ℕ) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    SharpSeedValue.benchmark X 1 a (a+n) p ≤
      SharpLowerGame.value SharpSeedValue.singleton.measure n (fun i ↦ p (a+i)) := by
  apply le_trans _ (value_shift SharpSeedValue.singleton.measure a n p hp)
  apply SharpSeedValue.benchmark_le (c:=0)
  intro seed
  obtain ⟨c,hc⟩ := local_nonempty seed.measure n (fun i ↦ p (a+i))
  apply le_csInf (show Set.Nonempty {r | SharpFreshGameCore.achievable seed.measure X 1 a (a+n) p r}
    from ⟨c,achievable_shift seed.measure a n p hc⟩)
  exact common_nonneg seed.measure a n p hp

/-- One announced schedule per horizon, chosen before the random seed space and the learner.
All losses and the nonempty witness interval are fixed before sampling the learner's seed. -/
theorem uniform_lower (T : ℕ) (hT : 64 ≤ T) :
    ∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧ ∀ seed : SharpSeedValue.Seed,
      ∀ A : SharpFreshGameCore.Policy seed.Ω ℝ X, ∃ b : Bool, ∃ a n : ℕ, 0<n ∧ a+n≤T ∧
        SharpFreshGameCore.admissible X 1 0 T (fun _ y ↦ slope b*y) ∧
        (T:ℝ)^(1/5:ℝ)/52 * SharpSeedValue.benchmark X 1 a (a+n) p <
          ∫ ω, SharpFreshGameCore.best X a (a+n) p (fun _ y ↦ slope b*y)
            (fun t ↦ A.play t (fun _ ↦ slope b) ω) ∂seed.measure := by
  obtain ⟨q,hq,hfits,hscale⟩ := padded_horizon T hT
  let m := 2*q^3
  let N := q^2*m
  let p := SharpLowerGame.paddedPrice m N
  have hp := SharpLowerGame.price_nonneg m N
  have hN : N ≤ T := by simpa only [N,m,PriceTiming.horizon_fifth_power] using hfits
  have hC : (T:ℝ)^(1/5:ℝ)/52 ≤ (q:ℝ)/13 := by linarith
  have hpos : 0 ≤ (T:ℝ)^(1/5:ℝ)/52 := by positivity
  refine ⟨p,hp,?_⟩
  intro seed A
  let A₀ := oldPolicy A
  obtain ⟨b,hw⟩ := hard_witness seed.measure q hq A₀
  have had : SharpFreshGameCore.admissible X 1 0 T (fun _ y ↦ slope b*y) := by
    intro t _ y _
    exact ⟨slope b, by cases b <;> norm_num [SharpLowerRandomized.slope], fun u _ ↦ by simp [RCLike.inner_apply',mul_comm,mul_sub,sub_mul]⟩
  refine ⟨b,?_⟩
  let x := fun (ω : seed.Ω) t ↦ A.play t (fun _ ↦ slope b) ω
  rcases hw with ⟨t,ht,hlo⟩ | hlo
  · change t ∈ Ioc 0 (N-1) at ht
    have htt := mem_Ioc.mp ht
    refine ⟨t-1,2,by decide,by omega,had,?_⟩
    have hc := (benchmark_le_local (t-1) 2 p hp).trans
      (SharpLowerGame.fresh_pair_value SharpSeedValue.singleton.measure _ (fun i ↦ hp _))
    have hrate := mul_le_mul_of_nonneg_left hc hpos
    have he (ω : seed.Ω) :
        SharpFreshGameCore.best X (t-1) (t-1+2) p (fun _ y ↦ slope b*y) (x ω) =
        pairRegret A₀ b m t ω := by
      exact (shifted_best (t-1) 2 p (fun _ y ↦ slope b*y) (x ω)
        (fun j ↦ position A₀ b (t-1+j) ω) (fun _ _ ↦ rfl)).trans
          (SharpLowerGame.pair_best m N t ht A₀ b ω)
    change _ < ∫ ω, SharpFreshGameCore.best _ _ _ _ _ (x ω) ∂seed.measure
    simp_rw [he]
    exact lt_of_le_of_lt (hrate.trans (by linarith)) hlo
  · have hq' : 0<q := by omega
    have hm : 0<m := by dsimp [m]; positivity
    have hn : 0<N := by dsimp [N]; positivity
    refine ⟨0,N,hn,by simpa using hN,had,?_⟩
    have hc := benchmark_le_local 0 N p hp
    simp only [Nat.zero_add] at hc
    have hceil := (mul_le_mul_of_nonneg_left
      (hc.trans (SharpLowerGame.fresh_prefix_value SharpSeedValue.singleton.measure hq' hm)) hpos)
    have he (ω : seed.Ω) :
        SharpFreshGameCore.best X 0 (0+N) p (fun _ y ↦ slope b*y) (x ω) =
        prefixRegret A₀ b m N ω := by
      have h := shifted_best 0 N p (fun _ y ↦ slope b*y) (x ω)
        (fun j ↦ position A₀ b (0+j) ω) (fun _ _ ↦ rfl)
      simp only [Nat.zero_add] at h ⊢
      exact h.trans (SharpLowerGame.prefix_best m N A₀ b ω)
    change _ < ∫ ω, SharpFreshGameCore.best _ _ _ _ _ (x ω) ∂seed.measure
    simp_rw [he]
    simp only [Nat.zero_add]
    exact lt_of_le_of_lt (hceil.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq
      (mul_comm _ _))) hlo

end
end CSC2421.SharpLowerCommon
