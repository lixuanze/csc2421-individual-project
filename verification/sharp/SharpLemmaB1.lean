import VarCapCore
import VarCapStopping

/-! Lemma B.1. A single causal Euclidean learner for varying announced gradient
caps and outgoing prices. The gradient at round t is observed after the decision. -/

namespace CSC2421.SharpLemmaB1

open Finset VarCapBase SharpNoticeBaseTune
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One policy for every scoring interval and every fixed comparison decision. -/
def algorithm (d : Domain E) (T N : ℕ) (H p : ℕ → ℝ) (g : ℕ → E) : ℕ → E :=
  VarCapProtocol.run d N (grid T) (seedBirth T) H p g

/-- Today's decision uses the cap and outgoing price announced today, and earlier gradients. -/
theorem causal (d : Domain E) (T N t : ℕ) {H H' p p' : ℕ → ℝ} {g g' : ℕ → E}
    (hH : ∀ k < N, k ≤ t → H k = H' k) (hp : ∀ k < N, k ≤ t → p (k+1) = p' (k+1))
    (hg : ∀ k < N, k < t → g k = g' k) :
    algorithm d T N H p g t = algorithm d T N H' p' g' t :=
  VarCapProtocol.run_notice d N (grid T) (seedBirth T) t hH hp hg

/-- Runs with the same horizon bound can stop at different times. As long as both are
still running, their decisions agree on the same observed prefix. -/
theorem before_stopping (d : Domain E) (T N M t : ℕ) (ht : t < N) (ht' : t < M)
    {H H' p p' : ℕ → ℝ} {g g' : ℕ → E}
    (hH : ∀ k ≤ t, H k = H' k) (hp : ∀ k ≤ t, p (k+1) = p' (k+1))
    (hg : ∀ k < t, g k = g' k) :
    algorithm d T N H p g t = algorithm d T M H' p' g' t :=
  VarCapStopping.same_before_stop d N M (grid T) (seedBirth T) t ht ht' hH hp hg

/-- The full varying-cap bound in original auxiliary units, including every outgoing move
on the interval. Only scored rounds have input restrictions. The same feasible trajectory
works for all windows and comparators. -/
theorem variable_outgoing (d : Domain E) {T N : ℕ} (hT : 1 ≤ T) (hN : N ≤ T)
    (H p : ℕ → ℝ) (g : ℕ → E) (hH : ∀ t < N, 1 ≤ H t ∧ H t ≤ (T:ℝ))
    (hp : ∀ t < N, 0 ≤ p (t+1) ∧ p (t+1) ≤ 2*T) (hg : ∀ t < N, ‖g t‖ ≤ H t) :
    let z := algorithm d T N H p g
    let L := budget T
    (1 ≤ L ∧ L ≤ (150 / Real.log 2) * (1 + Real.log (2*(T:ℝ)))) ∧
    (∀ t ≤ N, z t ∈ d.X) ∧
    ∀ a b (hab : a < b), b ≤ N → ∀ u ∈ d.X,
      let A := VarCapInterval.peak H p a b hab
      let V := ∑ t ∈ Ico a b, (‖g t‖^2 + p (t+1)*‖g t‖)
      (∑ t ∈ Ico a b, (⟪g t,z t-u⟫ + p (t+1)*dist (z t) (z (t+1)))) ≤
        17000*(L*A + Real.sqrt (L*V) + 1) := by
  intro z L
  let μ := VarCapProtocol.schedule N H p
  let h := VarCapProtocol.gradient N g
  have hH' (t : ℕ) : 1 ≤ μ.cap t ∧ μ.cap t ≤ (T:ℝ) :=
    ⟨VarCapProtocol.cap_lower (fun k hk ↦ (hH k hk).1) t,
      VarCapProtocol.cap_upper hT (fun k hk ↦ (hH k hk).2) t⟩
  have hp' (t : ℕ) : 0 ≤ μ (t+1) ∧ μ (t+1) ≤ 2*T :=
    ⟨VarCapProtocol.fee_nonneg (fun k hk ↦ (hp k hk).1) _,
      VarCapProtocol.fee_upper (fun k hk ↦ (hp k hk).2) _⟩
  have hg' (t : ℕ) : ‖h t‖ ≤ μ.cap t := VarCapProtocol.gradient_le hg t
  have seed (t : ℕ) : eligible μ (none : Index N (grid T)) t :=
    VarCapTune.seed_gate (hH' t).2 (hp' t).2
  refine ⟨⟨budget_one T, VarCapInterval.logarithmic_budget hT⟩, ?_, ?_⟩
  · exact fun t ht ↦ decision_mem d (seedBirth_pos T).le μ h (fun k ↦ (hp' k).1)
      (fun k _ ↦ hg' k) seed t ht
  intro a b hab hb u hu A V
  have live (t : ℕ) (ht : t ∈ Ico a b) := (mem_Ico.mp ht).2.trans_le hb
  obtain ⟨hm, hlo, hhi⟩ := VarCapInterval.peak_bounds hab
    (fun t ht ↦ hH t (live t ht)) (fun t ht ↦ hp t (live t ht))
  have eqg (t : ℕ) (ht : t ∈ Ico a b) : h t = g t := VarCapProtocol.gradient_eq g (live t ht)
  have eqp (t : ℕ) (ht : t ∈ Ico a b) : μ (t+1) = p (t+1) :=
    VarCapProtocol.fee_succ_eq p (live t ht)
  have loc (t : ℕ) (ht : t ∈ Ico a b) : μ.cap t + μ (t+1) ≤ A := by
    rw [show μ.cap t = H t from VarCapProtocol.cap_eq H (live t ht), eqp t ht]
    exact hm t ht
  have raw := VarCapCore.window d hN μ h hH' hp' hg' hab hb u hu hlo hhi loc
  change (∑ t ∈ Ico a b, (⟪h t,z t-u⟫ + μ (t+1)*dist (z t) (z (t+1)))) ≤
    17000*(L*A + Real.sqrt (L*(∑ t ∈ Ico a b, (‖h t‖^2 + μ (t+1)*‖h t‖))) + 1) at raw
  have E₁ : (∑ t ∈ Ico a b, (⟪h t,z t-u⟫ + μ (t+1)*dist (z t) (z (t+1)))) =
      ∑ t ∈ Ico a b, (⟪g t,z t-u⟫ + p (t+1)*dist (z t) (z (t+1))) := by
    apply sum_congr rfl
    intro t ht
    rw [eqg t ht, eqp t ht]
  have E₂ : (∑ t ∈ Ico a b, (‖h t‖^2 + μ (t+1)*‖h t‖)) = V := by
    apply sum_congr rfl
    intro t ht
    rw [eqg t ht, eqp t ht]
  rwa [E₁, E₂] at raw

end
end CSC2421.SharpLemmaB1
