import SharpNoticeBaseWeights
import OutgoingMovement

/-! Comparison with a projected account born at the start of the scored window.  The
weight at the final boundary is its updated mass before any retirement transfer. -/
open Finset
open Classical
open scoped RealInnerProductSpace
namespace CSC2421.SharpNoticeBase
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (d : Domain E) {T n : ℕ}

private theorem transfer_nonneg (p : ℕ → ℝ) (t : ℕ) (v : Index T n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (i : Index T n) : 0 ≤ transfer p t v i := by
  cases i with
  | none =>
    change 0 ≤ v none + ∑ i, if exits p t i then v i else 0
    exact add_nonneg (hv none) (sum_nonneg fun i _ ↦ by split <;> first | exact hv i | norm_num)
  | some j =>
    change 0 ≤ if exits p t (some j : Index T n) then 0 else v (some j)
    split <;> first | exact hv _ | norm_num

private theorem birth_weight_le {β : ℝ} (hβ : 0 ≤ β) (p : ℕ → ℝ) (g : ℕ → E)
    (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ 1)
    (hseed : ∀ t, eligible p (none : Index T n) t) ⦃a : ℕ⦄ (ha : a ≤ T) (i : Index T n) :
    birth β p a i ≤ weights d β p g a i := by
  cases a with
  | zero =>
    change _ ≤ (if i.isNone then (1:ℝ) else 0) + _
    split <;> linarith
  | succ t =>
    have hw := valid_weights d hβ p g hμ hg hseed t (by omega)
    exact le_add_of_nonneg_left (transfer_nonneg p t _ (update_nonnegative d hw (hμ t) (hg t (by omega))) i)

private theorem excess_gate {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w)
    (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ 1) (i : Index T n) (hgate : eligible p i t) :
    |rate i * excess d w p g t i| ≤ 1/32 ∧
    rate i * (excess d w p g t i)^2 ≤ 8*rate i*‖g t‖^2 +
      (average w p g t + penalty p g t i)/8 := by
  have hr := rate_pos i
  change rate i*(1+p (t+1)) ≤ _ at hgate
  have hμ : rate i*p (t+1) ≤ 1/4096 := by nlinarith only [hgate,hr]
  have hG : rate i*‖g t‖ ≤ 1/4096 := by
    have h := mul_le_mul_of_nonneg_left hg hr.le
    linarith only [rate_le i,h]
  have h := MovementRegret.GatedProdMovement.gate_bounds hp hr.le (norm_nonneg _) hG hμ
    (show |⟪g t,mix d g t w - (points d g t i:E)⟫| ≤ 2*‖g t‖ by
      linarith only [linear_gap d (g:=g) hw i,norm_nonneg (g t)])
    (average_bounds hw hp hg) (penalty_bounds hp hg i)
  simpa only [excess,add_sub_assoc] using h

/-- Tracking this account through the final pre-transfer weight proves its log potential
bound directly from the published weight update. -/
theorem comparator_log {β : ℝ} (hβ : 0 < β) (p : ℕ → ℝ) (g : ℕ → E)
    (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ 1)
    (hseed : ∀ t, eligible p (none : Index T n) t)
    (hcap : ∀ t ≤ T, ∑ i : Index T n, weights d β p g t i ≤ 2)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T) (j : Fin (n+1)) (ha : a < T+1)
    (helig : ∀ t ∈ Ico a b, eligible p (some (⟨a,ha⟩,j) : Index T n) t) :
    let i : Index T n := some (⟨a,ha⟩,j)
    let w := @weights _ _ _ d T n β p g
    let r := fun t ↦ excess d (w t) p g t i
    ∑ t ∈ Ico a b, (r t - rate i*(r t)^2) ≤ Real.log (2/β)/rate i := by
  classical
  intro i w r
  let W := fun t ↦ if t=b then update d p g (b-1) (w (b-1)) i else w t i
  have hv (t : ℕ) (ht : t ≤ T) := valid_weights d hβ.le p g hμ hg hseed t ht
  have hbirth : birth β p a i = β := by
    have he := helig a (mem_Ico.mpr ⟨le_rfl,hab⟩)
    change (if (a=a ∧ eligible p i a) then β else 0) = β
    rw [if_pos ⟨rfl,he⟩]
  have hstart : β ≤ W a := by
    dsimp only [W]; rw [if_neg (by omega : a ≠ b),← hbirth]
    exact birth_weight_le d hβ.le p g hμ hg hseed (by omega) i
  have hbprev : b-1 ≤ T := by omega
  have hend : W b ≤ 2 := by
    dsimp only [W]; rw [if_pos rfl]
    apply le_trans (single_le_sum (fun j _ ↦ update_nonnegative d (hv _ hbprev) (hμ _) (hg _ hbprev) j)
      (mem_univ i))
    rw [update_total d (hv _ hbprev)]
    exact hcap _ hbprev
  have gate (t : ℕ) (ht : t ∈ Ico a b) : |rate i*r t| ≤ 1/32 :=
    (excess_gate d (hv t (by have := (mem_Ico.mp ht).2; omega)) (hμ t) (hg t (by have := (mem_Ico.mp ht).2; omega)) i (helig t ht)).1
  have step (t : ℕ) (ht : t ∈ Ico a b) : W t*(1+rate i*r t) ≤ W (t+1) := by
    have hbound := mem_Ico.mp ht
    dsimp only [W,r]
    rw [if_neg (by omega : t ≠ b),← update_eq]
    by_cases hlast : t+1=b
    · rw [if_pos hlast, show b-1=t by omega]
    · rw [if_neg hlast]
      have enext := helig (t+1) (mem_Ico.mpr ⟨by omega,by omega⟩)
      have hn : exits p t i = false := by simp [exits,i] at enext ⊢; exact fun _ ↦ enext
      have heq : transfer p t (update d p g t (w t)) i = update d p g t (w t) i := by
        change (if exits p t i then 0 else _) = _
        rw [hn]; rfl
      change _ ≤ transfer p t (update d p g t (w t)) i + birth β p (t+1) i
      rw [heq]; exact le_add_of_nonneg_right (birth_nonneg hβ.le p _ i)
  have pos := MovementRegret.OutgoingMovement.account_positive W r (hβ.trans_le hstart) gate step
  exact MovementRegret.OutgoingMovement.account_log_telescope W r hab.le (rate_pos i) hβ
    hstart hend pos gate step


/-- The comparison account gives the displayed untuned rate when the proved one-step movement
charges are summed over this interval. Every other term below is derived from the actual bank. -/
theorem interval_regret {β : ℝ} (hβ : 0 < β) (hL : 1 ≤ Real.log (2/β))
    (p : ℕ → ℝ) (g : ℕ → E) (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ 1)
    (hseed : ∀ t, eligible p (none : Index T n) t)
    (hcap : ∀ t ≤ T, ∑ i : Index T n, weights d β p g t i ≤ 2)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T) (j : Fin (n+1)) (ha : a < T+1)
    (helig : ∀ t ∈ Ico a b, eligible p (some (⟨a,ha⟩,j) : Index T n) t)
    (u : E) (hu : u ∈ d.X) (M : ℝ) (hM : 0 ≤ M) (hloc : ∀ t ∈ Ico a b, p (t+1) ≤ M)
    (charge : ℕ → ℝ) (hcharge : ∑ t ∈ Ico a b, charge t ≤ 1)
    (hmove : ∀ t ∈ Ico a b,
      p (t+1)*dist (decision d T n β p g t) (decision d T n β p g (t+1)) ≤
        average (@weights _ _ _ d T n β p g t) p g t / 4 + charge t) :
    let i : Index T n := some (⟨a,ha⟩,j)
    let V := ∑ t ∈ Ico a b, (‖g t‖^2 + p (t+1)*‖g t‖)
    ∑ t ∈ Ico a b, (⟪g t,decision d T n β p g t - u⟫ +
      p (t+1)*dist (decision d T n β p g t) (decision d T n β p g (t+1))) ≤
      2*Real.log (2/β)/rate i + 73*rate i*V + 72*M + 1 := by
  intro i V
  let η := rate i
  have hη : 0 < η := rate_pos i
  let I := Ico a b
  let w := @weights _ _ _ d T n β p g
  let x := decision d T n β p g
  let X := fun t ↦ (points d g t i : E)
  let e := fun t ↦ excess d (w t) p g t i
  let P := fun t ↦ average (w t) p g t
  let A := fun t ↦ ⟪g t,X t-u⟫
  let S := fun t ↦ ‖g t‖^2 + p (t+1)*‖g t‖
  let k := fun t ↦ if t+1=b then (1:ℝ) else 0
  have hc := comparator_log d hβ p g hμ hg hseed hcap hab hb j ha helig
  change (∑ t ∈ I, (e t-η*(e t)^2)) ≤ Real.log (2/β)/η at hc
  have hsum : (∑ t ∈ I, (⟪g t,x t-u⟫+p (t+1)*dist (x t) (x (t+1)))) ≤
      (∑ t ∈ I, (e t-η*(e t)^2)) + (∑ t ∈ I, A t) +
      (72*η)*(∑ t ∈ I, S t) + (72*M)*(∑ t ∈ I, k t) + ∑ t ∈ I, charge t := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have ht' := mem_Ico.mp ht
    have hv := valid_weights d hβ.le p g hμ hg hseed t (by omega)
    have hquad := (excess_gate d hv (hμ t) (hg t (by omega)) i (helig t ht)).2
    change η*(e t)^2 ≤ 8*η*‖g t‖^2+(P t+penalty p g t i)/8 at hquad
    have hP := (average_bounds hv (hμ t) (hg t (by omega))).1
    change 0 ≤ P t at hP
    have hR : e t = ⟪g t,x t-u⟫ - A t + P t - penalty p g t i := by
      dsimp only [e,excess,x,decision,A,X,P,w]
      rw [inner_sub_right, inner_sub_right, inner_sub_right]; ring
    have hret : (if exits p t i then (1:ℝ) else 0) ≤ k t := by
      by_cases hl : t+1=b
      · simp [k,hl]; split <;> norm_num
      · have hnext := helig (t+1) (mem_Ico.mpr ⟨by omega,by omega⟩)
        simp [exits,i] at hnext ⊢
        simp [k,hl,hnext]
    have he : p (t+1)*(if exits p t i then 1 else 0) ≤ M*k t :=
      mul_le_mul (hloc t ht) hret (by split <;> norm_num) hM
    have hpen : penalty p g t i ≤ 64*p (t+1)*(η*‖g t‖)+64*M*k t := by
      dsimp only [penalty,η]
      nlinarith only [he]
    have ho := hmove t ht
    change p (t+1)*dist (x t) (x (t+1)) ≤ P t / 4 + charge t at ho
    have hgg := mul_nonneg hη.le (sq_nonneg ‖g t‖)
    dsimp only [S]
    linarith only [hquad,hR,hP,hpen,ho,hgg]
  have hk : (∑ t ∈ I, k t) ≤ 1 := by
    have hx (t : ℕ) : (t+1=b) ↔ t=b-1 := by omega
    simp only [k,hx,Finset.sum_ite_eq',Finset.mem_Ico,I]
    split <;> norm_num
  have hA := projected_account_interval d g hu hab.le hη
  change 2*η*(∑ t ∈ I, A t) ≤ 1+η^2*∑ t ∈ I, ‖g t‖^2 at hA
  have hSV : (∑ t ∈ I, ‖g t‖^2) ≤ V := by
    apply sum_le_sum; intro t ht
    exact le_add_of_nonneg_right (mul_nonneg (hμ t) (norm_nonneg _))
  have hV : 0 ≤ V := sum_nonneg fun t _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (hμ t) (norm_nonneg _))
  have hA' : (∑ t ∈ I, A t) ≤ Real.log (2/β)/η+η*V := by
    apply le_of_not_gt
    intro bad
    have hbad := mul_lt_mul_of_pos_right bad hη
    rw [add_mul,div_mul_cancel₀ _ hη.ne'] at hbad
    nlinarith only [hA,hL,mul_le_mul_of_nonneg_left hSV (sq_nonneg η),
      mul_nonneg (sq_nonneg η) hV,hbad]
  have hkc := mul_le_mul_of_nonneg_left hk (show 0 ≤ 72*M by positivity)
  change (∑ t ∈ I, (⟪g t,x t-u⟫+p (t+1)*dist (x t) (x (t+1)))) ≤ _
  have hv : (∑ t ∈ I,S t)=V := rfl
  rw [hv] at hsum
  dsimp only [η] at hc hA' hsum
  rw [mul_div_assoc]
  linarith only [hsum, hc, hA', hkc, hcharge]

end
end CSC2421.SharpNoticeBase
