import SharpFreshGameCore

/-! The fresh-start benchmark is the infimum over policies of the supremum of expected
best-comparator regret over oblivious losses and valid supporting feedback. All extrema
in this file have nonempty, bounded defining score sets. -/

namespace CSC2421.SharpGameValue

open Finset MeasureTheory SharpFreshGameCore
open scoped InnerProductSpace
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The integral is taken over the policy's seed after the loss sequence is fixed. -/
def scores {X : Set E} (A : Policy Ω E X) (G : ℝ) (a b : ℕ) (p : ℕ → ℝ) : Set ℝ :=
  {v | ∃ f h, admissible X G a b f ∧ supports A G a b f h ∧
    Integrable (fun ω ↦ best X a b p f (path A a h ω)) μ ∧
    v = ∫ ω, best X a b p f (path A a h ω) ∂μ}

/-- Zero losses produce a feasible, integrable score for an arbitrary policy. Its
movement fees are nonnegative and its decisions see an all-zero gradient history. -/
theorem zero_score {X : Set E} (hne : X.Nonempty) {D G : ℝ} (hG : 0 ≤ G)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ D) (a b : ℕ) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (A : Policy Ω E X) :
    ∃ v ∈ scores μ A G a b p, 0 ≤ v := by
  let h := fun (_ : Ω) (_ : ℕ) ↦ (0:E)
  let f := fun (_ : ℕ) (_ : E) ↦ (0:ℝ)
  let x := fun ω ↦ path A a h ω
  let fee := fun ω ↦ ∑ t ∈ Ico a (b-1), p (t+1)*‖x ω (t+1)-x ω t‖
  have hpos : ∀ ω, 0 ≤ fee ω := fun _ ↦ sum_nonneg (fun t _ ↦ mul_nonneg (hp _) (norm_nonneg _))
  have himage (ω : Ω) : ((fun u ↦ regret a b p f (x ω) u) '' X) = {fee ω} := by
    ext c
    constructor
    · rintro ⟨_,_,rfl⟩
      simp [regret, f, fee]
    · rintro rfl
      exact ⟨hne.choose,hne.choose_spec,by simp [regret,f,fee]⟩
  have hb (ω : Ω) : best X a b p f (x ω) = fee ω := by
    rw [best, himage, csSup_singleton]
  have hm (t : ℕ) : Measurable (fun ω ↦ x ω t) :=
    A.measurable (t-a) (fun _ ↦ 0)
  have hmem (ω : Ω) (t : ℕ) : x ω t ∈ X := A.feasible _ _ _
  have hfee : Integrable fee μ := by
    apply integrable_finset_sum
    intro t _
    apply Integrable.const_mul
    apply (integrable_const D).mono'
      (((hm (t+1)).sub (hm t)).norm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using
        hdiam _ (hmem ω (t+1)) _ (hmem ω t)
  have hfb : (fun ω ↦ best X a b p f (path A a h ω)) = fee := funext hb
  refine ⟨∫ ω, fee ω ∂μ, ⟨f,h,?_,?_,?_,?_⟩, integral_nonneg hpos⟩
  · intro t _ x _
    refine ⟨0, by simpa using hG, fun _ _ ↦ by simp [f]⟩
  · intro ω t _
    exact ⟨by simpa [h] using hG, fun _ _ ↦ by simp [f,h]⟩
  · rwa [hfb]
  · rw [hfb]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Every score has a common finite upper bound. This proves that taking the real sSup
is legitimate, even for randomized policies whose moves depend on their gradients. -/
theorem scores_bounded {X : Set E} (hne : X.Nonempty) {D G : ℝ} (hG : 0 ≤ G)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ D) (a b : ℕ) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (A : Policy Ω E X) : BddAbove (scores μ A G a b p) := by
  let C := (∑ _t ∈ Ico a b, G*D) + ∑ t ∈ Ico a (b-1), p (t+1)*D
  refine ⟨C, ?_⟩
  rintro _ ⟨f,h,_,hs,hi,rfl⟩
  have hbound (ω : Ω) : best X a b p f (path A a h ω) ≤ C := by
    apply best_le hne
    intro u hu
    apply add_le_add
    · apply sum_le_sum
      intro t ht
      obtain ⟨hg,hl⟩ := hs ω t ht
      exact (hl _ hu).trans ((real_inner_le_norm _ _).trans
        (mul_le_mul hg (hdiam _ (A.feasible _ _ _) _ hu) (norm_nonneg _) hG))
    · apply sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hdiam _ (A.feasible _ _ _) _ (A.feasible _ _ _)) (hp _)
  simpa using integral_mono hi (integrable_const C) hbound

/-- The achievable-ceiling formulation is exactly the infimum of the worst expected
regret of each policy, with the comparator supremum taken separately inside each integral. -/
theorem inf_sup_identity {X : Set E} (hne : X.Nonempty) {D G : ℝ} (hG : 0 ≤ G)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ D) (a b : ℕ) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    value μ X G a b p = sInf (Set.range (fun A : Policy Ω E X ↦ sSup (scores μ A G a b p))) := by
  let worst := fun A : Policy Ω E X ↦ sSup (scores μ A G a b p)
  have hnon (A : Policy Ω E X) : (scores μ A G a b p).Nonempty := by
    obtain ⟨v,hv,_⟩ := zero_score μ hne hG hdiam a b p hp A
    exact ⟨v,hv⟩
  have hbdd (A : Policy Ω E X) := scores_bounded μ hne hG hdiam a b p hp A
  have hpos (A : Policy Ω E X) : 0 ≤ worst A := by
    obtain ⟨v,hv,h₀⟩ := zero_score μ hne hG hdiam a b p hp A
    exact h₀.trans (le_csSup (hbdd A) hv)
  have hiff (c : ℝ) : achievable μ X G a b p c ↔ ∃ A : Policy Ω E X, worst A ≤ c := by
    constructor
    · rintro ⟨A,ha⟩
      refine ⟨A,csSup_le (hnon A) ?_⟩
      rintro _ ⟨f,h,hf,hs,hi,rfl⟩
      exact ha f h hf hs hi
    · rintro ⟨A,hw⟩
      refine ⟨A,fun f h hf hs hi ↦ ?_⟩
      exact le_trans (le_csSup (hbdd A) ⟨f,h,hf,hs,hi,rfl⟩) hw
  have hr : (Set.range worst).Nonempty := by
    obtain ⟨c,hc⟩ := achievable_nonempty μ hG hne.choose_spec hdiam a b p
    obtain ⟨A,_⟩ := (hiff c).mp hc
    exact ⟨_, A, rfl⟩
  have hcr : BddBelow (Set.range worst) := ⟨0, fun _ ⟨A,he⟩ ↦ he ▸ hpos A⟩
  have hca : BddBelow {c | achievable μ X G a b p c} := by
    refine ⟨0, ?_⟩
    intro c hc
    obtain ⟨A,hA⟩ := (hiff c).mp hc
    exact (hpos A).trans hA
  apply le_antisymm
  · apply le_csInf hr
    rintro c ⟨A,rfl⟩
    exact csInf_le hca ((hiff _).mpr ⟨A,le_rfl⟩)
  · apply le_csInf (achievable_nonempty μ hG hne.choose_spec hdiam a b p)
    intro c hc
    obtain ⟨A,hA⟩ := (hiff c).mp hc
    exact (csInf_le hcr ⟨A,rfl⟩).trans hA

end
end CSC2421.SharpGameValue
