import SharpLemmaB1
import SharpRescale

/-! The round-by-round learner of Algorithm 2. Its virtual outgoing price is constant
on real edges and zero on the terminal edge. -/
namespace CSC2421.AlgoTwoPrice

open Finset SharpNoticeBaseTune VarCapBase
open scoped RealInnerProductSpace
noncomputable section

def ceilFee (T : ℕ) (p : ℕ → ℝ) : ℝ :=
  if h : (Ico 1 T).Nonempty then (Ico 1 T).sup' h p else 0

def floorFee (T : ℕ) (p : ℕ → ℝ) : ℝ :=
  if h : (Ico 1 T).Nonempty then (Ico 1 T).inf' h p else 0

def kappa (T : ℕ) (p : ℕ → ℝ) : ℝ := (1 + ceilFee T p) / (1 + floorFee T p)

theorem fee_range (T : ℕ) (p : ℕ → ℝ) (hp : ∀ t, 0≤p t) :
    (0 ≤ floorFee T p ∧ floorFee T p ≤ ceilFee T p) ∧
    ∀ t, t+1<T → floorFee T p ≤ p (t+1) ∧ p (t+1) ≤ ceilFee T p := by
  classical
  unfold floorFee ceilFee
  split
  · rename_i h
    obtain ⟨s,hs⟩ := h
    refine ⟨⟨le_inf' _ _ (fun k _ ↦ hp k), (inf'_le _ hs).trans (le_sup' _ hs)⟩,?_⟩
    intro t ht
    have hm : t+1 ∈ Ico 1 T := mem_Ico.mpr ⟨by omega,ht⟩
    exact ⟨inf'_le _ hm,le_sup' _ hm⟩
  · rename_i h
    refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
    intro t ht
    exact (h ⟨t+1,mem_Ico.mpr ⟨by omega,ht⟩⟩).elim

def virtualPrice (T : ℕ) (c : ℝ) (s : ℕ) : ℝ := if s<T then c else 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bank (d : SharpLearner.Domain E) (T : ℕ) (c : ℝ) (g : ℕ → E) :=
  SharpLemmaB1.algorithm d T T (fun _ ↦ 1) (virtualPrice T c) g

def action (d : SharpLearner.Domain E) (T : ℕ) (p : ℕ → ℝ) (g : ℕ → E) (t : ℕ) : E :=
  if (T:ℝ) ≤ ceilFee T p then d.start else bank d T (ceilFee T p) g t

theorem causal (d : SharpLearner.Domain E) (T : ℕ) (p : ℕ → ℝ) (g g' : ℕ → E) (t : ℕ)
    (hg : ∀ k < t, g k = g' k) : action d T p g t = action d T p g' t := by
  unfold action
  split
  · rfl
  · exact SharpLemmaB1.causal d T T t (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun k _ ↦ hg k)

private theorem virtual_bounds {T : ℕ} {c : ℝ} (hc : 0 ≤ c) (hcT : c ≤ T) (t : ℕ) :
    0 ≤ virtualPrice T c (t+1) ∧ virtualPrice T c (t+1) ≤ 2*T := by
  unfold virtualPrice
  split <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) T]

theorem bank_mem (d : SharpLearner.Domain E) (T : ℕ) (hT : 1≤T) {c : ℝ} (hc : 0≤c)
    (hcT : c<T) (g : ℕ → E) (hg : ∀ t<T, ‖g t‖ ≤ 1) (t : ℕ) (ht : t ≤ T) :
    bank d T c g t ∈ d.X :=
  ((SharpLemmaB1.variable_outgoing d hT le_rfl (fun _ ↦ 1) (virtualPrice T c) g
    (fun _ _ ↦ ⟨le_rfl,by change (1:ℝ) ≤ T; exact_mod_cast hT⟩) (fun k _ ↦ virtual_bounds hc hcT.le k) hg).2.1 t ht)

theorem feasible (d : SharpLearner.Domain E) (T : ℕ) (hT : 1≤T) (p : ℕ → ℝ)
    (hp : ∀ t, 0≤p t) (g : ℕ → E) (hg : ∀ t<T, ‖g t‖ ≤ 1) (t : ℕ) (ht : t ≤ T) :
    action d T p g t ∈ d.X := by
  unfold action
  split
  · exact d.start_mem
  · rename_i h
    have hfee := (fee_range T p hp).1
    exact bank_mem d T hT (hfee.1.trans hfee.2) (lt_of_not_ge h) g hg t ht

/-- On a constant-price run no active account retires. The actual movement of the
mixture costs at most a constant on each internal edge, even on short windows. -/
theorem bank_move (d : SharpLearner.Domain E) {T : ℕ} (hT : 1≤T) {c : ℝ} (hc : 0≤c)
    (hcT : c<T) (g : ℕ → E) (hg : ∀ t<T, ‖g t‖ ≤ 1) (t : ℕ) (ht : t+1<T) :
    c*dist (bank d T c g t) (bank d T c g (t+1)) ≤ 2 := by
  let p := VarCapProtocol.schedule T (fun _ ↦ 1) (virtualPrice T c)
  let v := VarCapProtocol.gradient T g
  let w := @weights _ _ _ d T (grid T) (seedBirth T) p v t
  have hcap (s : ℕ) : p.cap s = 1 := by simp [p,VarCapProtocol.schedule,VarCapProtocol.cap]
  have hμ (s : ℕ) : 0≤p (s+1) ∧ p (s+1) ≤ 2*T :=
    ⟨VarCapProtocol.fee_nonneg (fun k _ ↦ (virtual_bounds hc hcT.le k).1) _,
      VarCapProtocol.fee_upper (fun k _ ↦ (virtual_bounds hc hcT.le k).2) _⟩
  have hvc (s : ℕ) : ‖v s‖ ≤ p.cap s := VarCapProtocol.gradient_le (p:=virtualPrice T c) hg s
  have seed (s : ℕ) : eligible p (none : Index T (grid T)) s :=
    VarCapTune.seed_gate (by rw [hcap]; exact_mod_cast hT) (hμ s).2
  have hw : Valid p t w := valid_weights d (seedBirth_pos T).le p v (fun k ↦ (hμ k).1)
    (fun s _ ↦ hvc s) seed t (by omega)
  have pnow : p (t+1) = c := by
    rw [show p (t+1) = virtualPrice T c (t+1) from VarCapProtocol.fee_succ_eq _ (by omega)]
    simp [virtualPrice,ht]
  have pnext : p (t+2) ≤ c := by
    rw [show p (t+2) = virtualPrice T c (t+2) from VarCapProtocol.fee_succ_eq _ ht]
    unfold virtualPrice; split <;> linarith
  have hn : ‖v t‖ ≤ 1 := (hvc t).trans_eq (hcap t)
  have free (i : Index T (grid T)) (hi : w i ≠ 0) : exits p t i = false := by
    have he := hw.gate i hi
    have hnext : eligible p i (t+1) := by
      unfold eligible at he ⊢
      rw [hcap,pnow] at he
      rw [hcap]
      exact (mul_le_mul_of_nonneg_left (add_le_add_left pnext 1) (rate_pos i).le).trans he
    cases i <;> simp [exits,hnext]
  have pen (i : Index T (grid T)) (hi : w i ≠ 0) : penalty p v t i ≤ 1 := by
    have hcheap := (gate_components (hμ t).1 (hvc t) i (hw.gate i hi)).2
    have low := mul_le_mul hcheap hn (norm_nonneg _) (by norm_num)
    rw [penalty,free i hi]
    simp only [Bool.false_eq_true,if_false,add_zero]
    nlinarith only [low]
  have hav : average w p v t ≤ 1 := by
    calc
      _ ≤ ∑ i, probability w i * 1 := by
        apply sum_le_sum; intro i _
        by_cases hi : w i=0
        · simp [SharpNoticeBase.probability,hi]
        · exact mul_le_mul_of_nonneg_left (pen i hi) ((distribution hw).1 i)
      _ = 1 := by simpa using (distribution hw).2
  have move := VarCapMotion.one_step_movement d (seedBirth_pos T).le p v (fun k ↦ (hμ k).1)
    (fun s _ ↦ hvc s) seed t (by omega)
  have charge' := VarCapTune.fee_le_charge (hμ t).2
  have charge_one : charge T ≤ 1 := by
    have one := window_births (a:=t) (b:=t+1) (T:=T) ht.le
    simpa using one
  change p (t+1)*dist (bank d T c g t) (bank d T c g (t+1)) ≤ average w p v t /4+_ at move
  rw [pnow] at move charge'
  linarith only [move, charge', charge_one, hav]

end
end CSC2421.AlgoTwoPrice
