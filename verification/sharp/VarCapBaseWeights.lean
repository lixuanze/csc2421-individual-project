import VarCapBase
import GatedProdMovement
import Mathlib.Algebra.BigOperators.Option

/-! Positivity, support, feasibility and raw-mass conservation of the concrete Appendix B bank. -/
open Finset
open Classical
open scoped RealInnerProductSpace
namespace CSC2421.VarCapBase
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (d : Domain E) {T n : ℕ}

structure Valid (p : Schedule) (t : ℕ) (w : Index T n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  seed : 0 < w none
  gate : ∀ i, w i ≠ 0 → eligible p i t

theorem rate_le (i : Index T n) : rate i ≤ 1/4096 := by
  unfold rate
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem denominator_pos {p t} {w : Index T n → ℝ} (hw : Valid p t w) :
    0 < ∑ i, w i*rate i := by
  exact lt_of_lt_of_le (mul_pos hw.seed (rate_pos none))
    (single_le_sum (fun i _ ↦ mul_nonneg (hw.nonneg i) (rate_pos i).le) (mem_univ none))

theorem distribution {p t} {w : Index T n → ℝ} (hw : Valid p t w) :
    (∀ i, 0 ≤ probability w i) ∧ ∑ i, probability w i = 1 := by
  have hZ := denominator_pos hw
  refine ⟨fun i ↦ div_nonneg (mul_nonneg (hw.nonneg i) (rate_pos i).le) hZ.le, ?_⟩
  simp only [probability, ← Finset.sum_div, div_self hZ.ne']

theorem mix_mem (g : ℕ → E) {p t} {w : Index T n → ℝ} (hw : Valid p t w) :
    mix d g t w ∈ d.X :=
  d.convex.sum_mem (fun i _ ↦ (distribution hw).1 i) (distribution hw).2
    (fun i _ ↦ (points d g t i).property)

def average (w : Index T n → ℝ) (p : Schedule) (g : ℕ → E) (t : ℕ) : ℝ :=
  ∑ i, probability w i * penalty p g t i

def excess (w : Index T n → ℝ) (p : Schedule) (g : ℕ → E) (t : ℕ) (i : Index T n) : ℝ :=
  ⟪g t, mix d g t w - (points d g t i:E)⟫ + average w p g t - penalty p g t i

theorem update_eq (w : Index T n → ℝ) (p : Schedule) (g : ℕ → E) (t : ℕ) (i : Index T n) :
    update d p g t w i = w i * (1 + rate i * excess d w p g t i) := by
  unfold update excess mix average
  simp only [inner_sub_right, inner_sum, real_inner_smul_right, mul_add, sum_add_distrib]
  ring

omit [InnerProductSpace ℝ E] in
theorem gate_components {p : Schedule} {g : ℕ → E} {t : ℕ} (hp : 0 ≤ p (t+1))
    (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) (hgate : eligible p i t) :
    rate i * ‖g t‖ ≤ 1/4096 ∧ rate i * p (t+1) ≤ 1/4096 := by
  change rate i * (p.cap t + p (t+1)) ≤ _ at hgate
  rw [mul_add] at hgate
  have hr := (rate_pos i).le
  have hG := mul_le_mul_of_nonneg_left hg hr
  have hc := mul_nonneg hr ((norm_nonneg _).trans hg)
  exact ⟨by linarith only [hgate,hG,mul_nonneg hr hp], by linarith only [hgate,hc]⟩

omit [InnerProductSpace ℝ E] in
theorem penalty_nonneg {p : Schedule} {t : ℕ} (hp : 0 ≤ p (t+1)) (g : ℕ → E)
    (i : Index T n) : 0 ≤ penalty p g t i := by
  unfold penalty
  have hr := (rate_pos i).le
  split <;> positivity

omit [InnerProductSpace ℝ E] in
theorem penalty_bounds {p : Schedule} {g : ℕ → E} {t : ℕ}
    (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) (hgate : eligible p i t) :
    0 ≤ penalty p g t i ∧ penalty p g t i ≤ 64*p (t+1)*(1+1/4096) := by
  refine ⟨penalty_nonneg hp _ i, ?_⟩
  have h := (gate_components hp hg i hgate).1
  unfold penalty
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split <;> linarith

omit [InnerProductSpace ℝ E] in
theorem average_bounds {p : Schedule} {g : ℕ → E} {t : ℕ} {w : Index T n → ℝ}
    (hw : Valid p t w) (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) :
    0 ≤ average w p g t ∧ average w p g t ≤ 64*p (t+1)*(1+1/4096) := by
  obtain ⟨hn,hs⟩ := distribution hw
  refine ⟨sum_nonneg (fun i _ ↦ mul_nonneg (hn i) (penalty_nonneg hp g i)), ?_⟩
  calc
    _ ≤ ∑ i, probability w i * (64*p (t+1)*(1+1/4096)) := by
      apply sum_le_sum
      intro i _
      by_cases hi : w i = 0
      · simp [probability,hi]
      · exact mul_le_mul_of_nonneg_left (penalty_bounds hp hg i (hw.gate i hi)).2 (hn i)
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem linear_gap {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w) (i : Index T n) :
    |⟪g t,mix d g t w-(points d g t i:E)⟫| ≤ ‖g t‖ := by
  have h := d.diam _ (mix_mem d g hw) _ (points d g t i).property
  exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
    (mul_one _)

theorem gain_bound {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w)
    (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) (hi : w i ≠ 0) :
    |rate i * excess d w p g t i| ≤ 1/32 := by
  have hgate := hw.gate i hi
  obtain ⟨hG,hμ⟩ := gate_components hp hg i hgate
  have h := MovementRegret.GatedProdMovement.gate_bounds hp (rate_pos i).le (norm_nonneg _) hG hμ
    (show |⟪g t,mix d g t w - (points d g t i:E)⟫| ≤ 2*‖g t‖ by
      linarith only [linear_gap d (g:=g) hw i,norm_nonneg (g t)])
    (average_bounds hw hp hg) (penalty_bounds hp hg i hgate)
  simpa only [excess,add_sub_assoc] using h.1

theorem update_positive {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w)
    (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) (hi : 0 < w i) :
    0 < update d p g t w i := by
  rw [update_eq]
  exact mul_pos hi (by linarith [(abs_le.mp (gain_bound d hw hp hg i hi.ne')).1])

theorem update_nonnegative {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w)
    (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) :
    0 ≤ update d p g t w i := by
  rcases (hw.nonneg i).eq_or_lt with he | he
  · simp [update,←he]
  · exact (update_positive d hw hp hg i he).le

theorem update_total {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w) :
    ∑ i, update d p g t w i = ∑ i, w i := by
  let s := fun i : Index T n ↦ ⟪g t,(points d g t i:E)⟫ + penalty p g t i
  let Z := ∑ i, w i * rate i
  let A := ∑ i, probability w i * s i
  have hZ : Z ≠ 0 := (denominator_pos hw).ne'
  have hA : Z*A = ∑ i, w i * rate i * s i := by
    dsimp only [A]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    change Z * (w i * rate i / Z * s i) = _
    field_simp
  change ∑ i, w i*(1+rate i*(A-s i)) = _
  have hx (i : Index T n) : w i*(1+rate i*(A-s i)) = w i+(w i*rate i*A-w i*rate i*s i) := by ring
  simp only [hx,sum_add_distrib,sum_sub_distrib,←sum_mul]
  change _+ (Z*A- _) = _
  rw [hA,sub_self,add_zero]

theorem transfer_total (p : Schedule) (t : ℕ) (v : Index T n → ℝ) :
    ∑ i, transfer p t v i = ∑ i, v i := by
  simp only [Fintype.sum_option,transfer,exits, Bool.false_eq_true,↓reduceIte, zero_add]
  rw [add_assoc]
  congr 1
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem birth_nonneg {β : ℝ} (hb : 0 ≤ β) (p : Schedule) (t : ℕ) (i : Index T n) :
    0 ≤ birth β p t i := by
  cases i with
  | none => simp [birth]
  | some j => simp only [birth]; split <;> positivity

theorem birth_le (β : ℝ) (hb : 0 ≤ β) (p : Schedule) (t : ℕ) (i : Index T n) :
    birth β p t i ≤ β := by
  cases i with
  | none => exact hb
  | some j => simp only [birth]; split <;> simp_all

theorem valid_weights {β : ℝ} (hβ : 0 ≤ β) (p : Schedule) (g : ℕ → E)
    (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ p.cap t)
    (hseed : ∀ t, eligible p (none : Index T n) t) (t : ℕ) (ht : t ≤ T) :
    Valid p t (@weights _ _ _ d T n β p g t) := by
  classical
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ (if i.isNone then 1 else 0) + _
      exact add_nonneg (by split <;> norm_num) (birth_nonneg hβ p 0 i)
    · norm_num [weights,birth]
    · intro i hi
      cases i with
      | none => exact hseed 0
      | some j =>
        by_contra hh
        simp [weights,birth,hh] at hi
  | succ t ih =>
    have hold := ih (by omega)
    let w : Index T n → ℝ := weights d β p g t
    let v := update d p g t w
    have hv := update_nonnegative d hold (hμ t) (hg t (by omega))
    have hs := update_positive d hold (hμ t) (hg t (by omega)) none hold.seed
    have htransfer (i : Index T n) : 0 ≤ transfer p t v i := by
      cases i with
      | none =>
        change 0 ≤ v none + ∑ i, if exits p t i then v i else 0
        exact add_nonneg (hv none) (sum_nonneg fun i _ ↦ by split <;> first | exact hv i | norm_num)
      | some j =>
        change 0 ≤ if exits p t (some j : Index T n) then 0 else v (some j)
        split <;> first | exact hv _ | norm_num
    refine ⟨fun i ↦ add_nonneg (htransfer i) (birth_nonneg hβ p (t+1) i), ?_, ?_⟩
    · change 0 < v none + (∑ i, if exits p t i then v i else 0) + 0
      have hsum : 0 ≤ ∑ i, if exits p t i then v i else 0 :=
        sum_nonneg fun i _ ↦ by split <;> first | exact hv i | norm_num
      linarith only [hs,hsum]
    · intro i hi
      cases i with
      | none => exact hseed (t+1)
      | some j =>
        by_contra hh
        have hlt : t < T := by omega
        simp [weights,birth,transfer,exits,hh,hlt] at hi


theorem update_le_two {p t} {g : ℕ → E} {w : Index T n → ℝ} (hw : Valid p t w)
    (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) :
    update d p g t w i ≤ 2*w i := by
  rcases (hw.nonneg i).eq_or_lt with h | h
  · simp [update,←h]
  · rw [update_eq, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ h.le
    linarith only [(abs_le.mp (gain_bound d hw hp hg i h.ne')).2]

theorem rate_min (i : Index T n) : rate (none : Index T n) ≤ rate i := by
  cases i with
  | none => exact le_rfl
  | some j =>
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < (2:ℝ)^j.2.val)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.2.isLt))

theorem denominator_lower {w : Index T n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : 1 ≤ ∑ i, w i) :
    rate (none : Index T n) ≤ ∑ i, w i*rate i := by
  calc
    _ ≤ (∑ i, w i)*rate (none : Index T n) := by
      simpa using mul_le_mul_of_nonneg_right h (rate_pos (none : Index T n)).le
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (rate_min i) (hw i)

theorem weight_total {β : ℝ} (hβ : 0 ≤ β) (p : Schedule) (g : ℕ → E)
    (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ p.cap t)
    (hseed : ∀ t, eligible p (none : Index T n) t) (t : ℕ) (ht : t ≤ T) :
    let W := ∑ i, @weights _ _ _ d T n β p g t i
    1 ≤ W ∧ W ≤ 1 + (t+1:ℕ)*(Fintype.card (Index T n):ℝ)*β := by
  have hb (k : ℕ) : (0 ≤ ∑ i : Index T n, birth β p k i) ∧
      (∑ i : Index T n, birth β p k i) ≤ Fintype.card (Index T n)*β := by
    refine ⟨sum_nonneg (fun i _ ↦ birth_nonneg hβ p k i), ?_⟩
    simpa using (sum_le_sum (s:=univ) fun (i : Index T n) _ ↦ birth_le β hβ p k i)
  dsimp only
  induction t with
  | zero =>
    have hseed0 : (∑ i : Index T n, if i.isNone then (1:ℝ) else 0) = 1 := by
      simp [Fintype.sum_option]
    simp only [weights, sum_add_distrib,hseed0,Nat.zero_add,Nat.cast_one,one_mul]
    constructor <;> linarith only [(hb 0).1,(hb 0).2]
  | succ t ih =>
    have h' := ih (by omega)
    have hv := valid_weights d hβ p g hμ hg hseed t (by omega)
    simp only [weights, sum_add_distrib,transfer_total,update_total d hv]
    push_cast at *
    constructor <;> nlinarith only [h'.1,h'.2,(hb (t+1)).1,(hb (t+1)).2]

theorem decision_mem {β : ℝ} (hβ : 0 ≤ β) (p : Schedule) (g : ℕ → E)
    (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ p.cap t)
    (hseed : ∀ t, eligible p (none : Index T n) t) (t : ℕ) (ht : t ≤ T) :
    decision d T n β p g t ∈ d.X :=
  mix_mem d g (valid_weights d hβ p g hμ hg hseed t ht)

end
end CSC2421.VarCapBase
