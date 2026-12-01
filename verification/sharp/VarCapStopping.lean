import VarCapProtocol

/-! Additional dormant accounts do not affect the learner. Runs ending at different rounds
therefore make identical decisions on every common pre-terminal prefix. -/

namespace CSC2421.VarCapStopping

open Finset VarCapBase VarCapProtocol
open scoped RealInnerProductSpace

noncomputable section

private def includeIndex {N M n : ℕ} (h : N ≤ M) : Index N n → Index M n
  | none => none
  | some (k,j) => some (⟨k.val,by omega⟩,j)

private theorem include_inj {N M n : ℕ} (h : N ≤ M) :
    Function.Injective (includeIndex (n:=n) h) := by
  intro a b he
  cases a with
  | none => cases b <;> simp_all [includeIndex]
  | some a =>
    rcases a with ⟨k,j⟩
    cases b with
    | none => simp [includeIndex] at he
    | some b =>
      rcases b with ⟨k',j'⟩
      simp [includeIndex,Fin.ext_iff] at he ⊢
      exact he

private theorem include_rate {N M n : ℕ} (h : N ≤ M) (i : Index N n) :
    rate (includeIndex h i) = rate i := by cases i <;> rfl

private theorem include_birth {N M n : ℕ} (h : N ≤ M) (t : ℕ) (ht : t < N) (β : ℝ)
    (p : Schedule) (i : Index N n) : birth β p t (includeIndex h i) = birth β p t i := by
  cases i with
  | none => rfl
  | some a => cases a; simp [includeIndex, birth, eligible, SharpNoticeBase.rate, ht, ht.trans_le h]

private theorem outside_birth {N M n : ℕ} (h : N ≤ M) (t : ℕ) (ht : t < N) (β : ℝ)
    (p : Schedule) (i : Index M n) (hi : i ∉ Set.range (includeIndex (n:=n) h)) :
    birth β p t i = 0 := by
  cases i with
  | none => rfl
  | some a =>
    rcases a with ⟨k,j⟩
    have hk : k.val ≠ t := by
      rintro rfl
      exact hi ⟨some (⟨k.val,by omega⟩,j), rfl⟩
    simp [birth, hk]

private theorem include_exit {N M n : ℕ} (h : N ≤ M) (p : Schedule) (t : ℕ) (ht : t < N)
    (i : Index N n) : exits p t (includeIndex h i) = exits p t i := by
  cases i with
  | none => rfl
  | some a => cases a; simp [includeIndex,exits,eligible,SharpNoticeBase.rate,ht,ht.trans_le h]

private def Extends {N M n : ℕ} (h : N ≤ M) (w : Index N n → ℝ) (v : Index M n → ℝ) : Prop :=
  (∀ i, w i = v (includeIndex h i)) ∧ (∀ i ∉ Set.range (includeIndex (n:=n) h), v i = 0)

private theorem probability_extends {N M n : ℕ} {h : N ≤ M} {w : Index N n → ℝ} {v : Index M n → ℝ}
    (hw : Extends h w v) : Extends h (probability w) (probability v) := by
  have hden : (∑ i, w i*rate i) = ∑ i, v i*rate i := by
    apply Fintype.sum_of_injective _ (include_inj h)
    · intro i hi; simp [hw.2 i hi]
    · intro i; rw [hw.1 i,include_rate]
  exact ⟨fun i ↦ by simp only [SharpNoticeBase.probability,hw.1 i,include_rate,hden],
    fun i hi ↦ by simp [SharpNoticeBase.probability,hw.2 i hi]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem include_point (d : Domain E) {N M n : ℕ} (h : N ≤ M) (g : ℕ → E) (t : ℕ)
    (i : Index N n) : points d g t (includeIndex h i) = points d g t i := by
  cases i <;> rfl

omit [InnerProductSpace ℝ E] in
private theorem include_penalty {N M n : ℕ} (h : N ≤ M) (p : Schedule) (g : ℕ → E)
    (t : ℕ) (ht : t < N) (i : Index N n) : penalty p g t (includeIndex h i) = penalty p g t i := by
  simp only [penalty, include_rate, include_exit h p t ht]

private theorem update_extends (d : Domain E) {N M n : ℕ} {h : N ≤ M} {w : Index N n → ℝ}
    {v : Index M n → ℝ} (hw : Extends h w v) (p : Schedule) (g : ℕ → E) (t : ℕ) (ht : t < N) :
    Extends h (update d p g t w) (update d p g t v) := by
  let score {U : ℕ} (i : Index U n) : ℝ := ⟪g t,(points d g t i:E)⟫ + penalty p g t i
  have hs (i : Index N n) : score (includeIndex h i) = score i := by
    simp only [score,include_point,include_penalty h p g t ht]
  have hprob := probability_extends hw
  have hmean : (∑ i, probability w i*score i) = ∑ i, probability v i*score i := by
    apply Fintype.sum_of_injective _ (include_inj h)
    · intro i hi; simp [hprob.2 i hi]
    · intro i; rw [hprob.1 i, hs i]
  constructor
  · intro i
    change w i * (1+rate i*((∑ j, probability w j*score j)-score i)) =
      v (includeIndex h i) * (1+rate (includeIndex h i)*((∑ j, probability v j*score j)-score _))
    rw [hw.1 i, include_rate, hs, hmean]
  · intro i hi; simp [update,hw.2 i hi]

private theorem transfer_extends {N M n : ℕ} {h : N ≤ M} {w : Index N n → ℝ} {v : Index M n → ℝ}
    (hw : Extends h w v) (p : Schedule) (t : ℕ) (ht : t < N) :
    Extends h (transfer p t w) (transfer p t v) := by
  have hsum : (∑ i, if exits p t i then w i else 0) = ∑ i, if exits p t i then v i else 0 := by
    apply Fintype.sum_of_injective _ (include_inj h)
    · intro i hi; simp [hw.2 i hi]
    · intro i; rw [hw.1 i,include_exit h p t ht]
  constructor
  · intro i
    cases i with
    | none => exact congrArg₂ (· + ·) (hw.1 none) hsum
    | some j =>
      change (if exits p t (some j) then 0 else w (some j)) =
        (if exits p t (includeIndex h (some j)) then 0 else v (includeIndex h (some j)))
      rw [hw.1,include_exit h p t ht]
  · intro i hi
    cases i with
    | none => exact False.elim (hi ⟨none,rfl⟩)
    | some j => simp [transfer,hw.2 (some j) hi]

private theorem weights_extend (d : Domain E) {N M n : ℕ} (h : N ≤ M) (β : ℝ)
    (p : Schedule) (g : ℕ → E) (t : ℕ) (ht : t < N) :
    Extends h (@weights _ _ _ d N n β p g t) (@weights _ _ _ d M n β p g t) := by
  induction t with
  | zero =>
    constructor
    · intro i
      simp only [weights,include_birth h 0 ht]
      cases i <;> rfl
    · intro i hi
      cases i with
      | none => exact False.elim (hi ⟨none,rfl⟩)
      | some j => simp only [weights,outside_birth h 0 ht β p (some j) hi]; simp
  | succ t ih =>
    have ht' : t < N := by omega
    have htrans := transfer_extends (update_extends d (ih ht') p g t ht') p t ht'
    constructor
    · intro i
      simpa only [weights,include_birth h (t+1) ht] using
        congrArg (· + birth β p (t+1) i) (htrans.1 i)
    · intro i hi
      change transfer p t _ i + birth β p (t+1) i = 0
      rw [htrans.2 i hi, outside_birth h (t+1) ht β p i hi, add_zero]

private theorem decision_extend (d : Domain E) {N M n : ℕ} (h : N ≤ M) (β : ℝ)
    (p : Schedule) (g : ℕ → E) (t : ℕ) (ht : t < N) :
    decision d N n β p g t = decision d M n β p g t := by
  let w := @weights _ _ _ d N n β p g t
  let v := @weights _ _ _ d M n β p g t
  have hprob := probability_extends (weights_extend (n:=n) d h β p g t ht)
  change (∑ i, probability w i • (points d g t i:E)) = ∑ i, probability v i • (points d g t i:E)
  apply Fintype.sum_of_injective _ (include_inj h)
  · intro i hi; change probability v i • _ = 0
    rw [show probability v i = 0 from hprob.2 i hi,zero_smul]
  · intro i; rw [show probability w i = _ from hprob.1 i,include_point]

/-- The learner need not know the number of rounds at the start. Any two runs still trading
at round t return the same action given the same announcements through t and gradients before t. -/
theorem same_before_stop (d : Domain E) (N M n : ℕ) (β : ℝ) (t : ℕ) (ht : t < N) (ht' : t < M)
    {H H' p p' : ℕ → ℝ} {g g' : ℕ → E}
    (hH : ∀ k ≤ t, H k = H' k) (hp : ∀ k ≤ t, p (k+1) = p' (k+1))
    (hg : ∀ k < t, g k = g' k) : run d N n β H p g t = run d M n β H' p' g' t := by
  let U := N+M
  have hN : N ≤ U := by dsimp [U]; omega
  have hM : M ≤ U := by dsimp [U]; omega
  calc
    _ = decision d U n β (schedule N H p) (gradient N g) t :=
      decision_extend d hN β _ _ t ht
    _ = decision d U n β (schedule M H' p') (gradient M g') t := by
      apply decision_notice
      · intro k hk; simpa only [cap_eq _ (lt_of_le_of_lt hk ht), cap_eq _ (lt_of_le_of_lt hk ht')]
          using hH k hk
      · intro s hs
        cases s with
        | zero => rfl
        | succ k =>
          have hk : k ≤ t := by omega
          simpa only [fee_succ_eq _ (lt_of_le_of_lt hk ht), fee_succ_eq _ (lt_of_le_of_lt hk ht')]
            using hp k hk
      · intro k hk
        simpa only [gradient_eq _ (lt_trans hk ht), gradient_eq _ (lt_trans hk ht')] using hg k hk
    _ = _ := (decision_extend d hM β _ _ t ht').symm

end
end CSC2421.VarCapStopping
