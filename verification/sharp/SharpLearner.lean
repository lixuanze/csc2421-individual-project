import SharpSpecialist
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Convex.Combination

/-! An explicit finite-horizon interval specialist pool for Lemma I.1.
Time is zero-based. An expert indexed by (a,b) is active at both endpoints.
-/

namespace CSC2421.SharpLearner

open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized compact convex decision set with a fixed feasible initial point. -/
structure Domain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Set E
  start : E
  start_mem : start ∈ X
  compact : IsCompact X
  convex : Convex ℝ X
  diam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 1

variable (d : Domain E)

private theorem projection_exists (x : E) :
    ∃ y ∈ d.X, ‖x-y‖ = ⨅ w : d.X, ‖x-w‖ :=
  exists_norm_eq_iInf_of_complete_convex ⟨d.start, d.start_mem⟩ d.compact.isComplete d.convex x

private def project (x : E) : E := (projection_exists d x).choose

private theorem project_mem (x : E) : project d x ∈ d.X :=
  (projection_exists d x).choose_spec.1

private theorem project_dist (x : E) {u : E} (hu : u ∈ d.X) :
    ‖project d x-u‖ ^ 2 ≤ ‖x-u‖ ^ 2 := by
  have hmin := (projection_exists d x).choose_spec.2
  have hi := (norm_eq_iInf_iff_real_inner_le_zero d.convex (project_mem d x)).mp hmin u hu
  have heq : x-u = (x-project d x) - (u-project d x) := by abel
  rw [heq, norm_sub_sq_real (x-project d x) (u-project d x), norm_sub_rev u (project d x)]
  nlinarith only [hi, sq_nonneg ‖x-project d x‖]

private def iter (v : ℕ → E) (a : ℕ) (η : ℝ) : ℕ → E
  | 0 => d.start
  | k+1 => project d (iter v a η k - η • v (a+k))

private theorem iter_mem (v : ℕ → E) (a k : ℕ) (η : ℝ) : iter d v a η k ∈ d.X := by
  cases k with
  | zero => exact d.start_mem
  | succ k => exact project_mem _ _

private theorem iter_regret (v : ℕ → E) (a r : ℕ) (hr : 0 < r)
    (hv : ∀ k < r, ‖v (a+k)‖ ≤ 1) {u : E} (hu : u ∈ d.X) :
    (∑ k ∈ range r, ⟪v (a+k), iter d v a (1/Real.sqrt r) k - u⟫) ≤ Real.sqrt r := by
  let η : ℝ := 1 / Real.sqrt r
  have hs : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hη : 0 < η := by dsimp [η]; positivity
  have hstep (k : ℕ) (hk : k < r) :
      2*η*⟪v (a+k), iter d v a η k-u⟫ ≤
      ‖iter d v a η k-u‖^2 - ‖iter d v a η (k+1)-u‖^2 + η^2 := by
    let y := iter d v a η k
    let g := v (a+k)
    have h := project_dist d (y - η • g) hu
    have heq : y-η • g-u = (y-u)-η • g := by abel
    rw [heq, norm_sub_sq_real (y-u) (η • g), real_inner_smul_right, real_inner_comm g (y-u),
      norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow] at h
    have hg : ‖g‖^2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 (hv k hk)
    have hc := mul_le_mul_of_nonneg_left hg (sq_nonneg η)
    change 2*η*⟪g, y-u⟫ ≤ ‖y-u‖^2 - ‖project d (y-η • g)-u‖^2 + η^2
    linarith only [h, hc]
  have hsum (m : ℕ) (hm : m ≤ r) :
      2*η*(∑ k ∈ range m, ⟪v (a+k), iter d v a η k-u⟫) ≤
      ‖d.start-u‖^2 - ‖iter d v a η m-u‖^2 + m*η^2 := by
    induction m with
    | zero => simp [iter]
    | succ m ih =>
      rw [sum_range_succ, mul_add, Nat.cast_succ]
      linarith only [ih (by omega), hstep m (by omega)]
  have hd := d.diam d.start d.start_mem u hu
  have hd' : ‖d.start-u‖^2 ≤ 1 := by nlinarith [norm_nonneg (d.start-u)]
  have heq : r*η^2 = 1 := by
    dsimp [η]
    field_simp
  have hfinal := hsum r le_rfl
  rw [heq] at hfinal
  have hnorm := sq_nonneg ‖iter d v a η r-u‖
  have hb : η*(∑ k ∈ range r, ⟪v (a+k), iter d v a η k-u⟫) ≤ 1 := by
    nlinarith only [hfinal, hd', hnorm]
  change (∑ k ∈ range r, ⟪v (a+k), iter d v a η k-u⟫) ≤ _
  rw [show η = (Real.sqrt (r:ℝ))⁻¹ by simp [η], ← div_eq_inv_mul] at hb
  simpa [η] using (div_le_iff₀ hs).mp hb

private abbrev Idx := ℕ × ℕ

private def pool (N : ℕ) := ((range N) ×ˢ (range N)).filter (fun i : Idx ↦ i.1 ≤ i.2)
private def active (N t : ℕ) := (pool N).filter (fun i : Idx ↦ i.1 ≤ t ∧ t ≤ i.2)
private def length (i : Idx) := i.2 + 1 - i.1
private def rate (i : Idx) : ℝ := 1 / (2 * Real.sqrt (length i))
private def expert (v : ℕ → E) (t : ℕ) (i : Idx) :=
  iter d v i.1 (1 / Real.sqrt (length i)) (t-i.1)

private def mix (N t : ℕ) (v : ℕ → E) (q : Idx → ℝ) :=
  (active N t).centerMass (fun i ↦ q i * rate i) (expert d v t)

private def weights (N : ℕ) (v : ℕ → E) : ℕ → Idx → ℝ
  | 0 => fun _ ↦ ((pool N).card : ℝ)⁻¹
  | t+1 => fun i ↦
    let q := weights N v t
    if i ∈ active N t then
      q i * (1 + rate i * ⟪v t, mix d N t v q - expert d v t i⟫)
    else q i

/-- Prediction of the active interval experts before receiving the round's gradient. -/
def prediction (N : ℕ) (v : ℕ → E) (t : ℕ) : E := mix d N t v (weights d N v t)

private theorem pool_spec {i : Idx} {N : ℕ} :
    i ∈ pool N ↔ i.1 < N ∧ i.2 < N ∧ i.1 ≤ i.2 := by
  simp [pool, and_assoc]

private theorem active_spec {i : Idx} {N t : ℕ} :
    i ∈ active N t ↔ i ∈ pool N ∧ i.1 ≤ t ∧ t ≤ i.2 := by simp [active]

private theorem active_nonempty {N t : ℕ} (ht : t < N) : (active N t).Nonempty :=
  ⟨(t,t), active_spec.mpr ⟨pool_spec.mpr ⟨ht, ht, le_rfl⟩, le_rfl, le_rfl⟩⟩

private theorem rate_bounds {i : Idx} {N : ℕ} (hi : i ∈ pool N) :
    0 < rate i ∧ rate i ≤ 1/2 := by
  have h := (pool_spec.mp hi).2.2
  have hlen : 1 ≤ length i := by dsimp [length]; omega
  have hroot : (1:ℝ) ≤ Real.sqrt (length i) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ length i by exact_mod_cast hlen)
  constructor
  · dsimp [rate]; positivity
  · apply one_div_le_one_div_of_le (by norm_num); linarith

private theorem active_den {N t : ℕ} (ht : t < N) (q : Idx → ℝ)
    (hq : ∀ i ∈ pool N, 0 < q i) : 0 < ∑ i ∈ active N t, q i * rate i := by
  apply sum_pos _ (active_nonempty ht)
  intro i hi
  have hh := (active_spec.mp hi).1
  exact mul_pos (hq i hh) (rate_bounds hh).1

private theorem mix_mem {N t : ℕ} (ht : t < N) (v : ℕ → E) (q : Idx → ℝ)
    (hq : ∀ i ∈ pool N, 0 < q i) : mix d N t v q ∈ d.X := by
  refine d.convex.centerMass_mem (fun i hi ↦ ?_) (active_den ht q hq) (fun i _ ↦ iter_mem ..)
  have hh := (active_spec.mp hi).1
  exact (mul_pos (hq i hh) (rate_bounds hh).1).le

private theorem abs_gain (v y z : E) (hv : ‖v‖ ≤ 1) (hy : y ∈ d.X) (hz : z ∈ d.X) :
    |⟪v, z-y⟫| ≤ 1 := by
  apply (abs_real_inner_le_norm v _).trans
  exact (mul_le_mul_of_nonneg_left (d.diam z hz y hy) (norm_nonneg v)).trans (by simpa using hv)

private theorem weight_pos {N t : ℕ} (ht : t ≤ N) (hN : 0 < N) (v : ℕ → E)
    (hv : ∀ j < t, ‖v j‖ ≤ 1) : ∀ i ∈ pool N, 0 < weights d N v t i := by
  induction t with
  | zero =>
    have hp := (active_nonempty hN).choose_spec
    have hcard := Finset.card_pos.mpr (show (pool N).Nonempty from
      ⟨_, (active_spec.mp hp).1⟩)
    intro i _
    simp only [weights, inv_pos, Nat.cast_pos]
    exact hcard
  | succ t ih =>
    have hq := ih (by omega) (fun j hj ↦ hv j (by omega))
    intro i hi
    simp only [weights]
    split_ifs with ha
    · apply mul_pos (hq i hi)
      have hg := abs_gain d (v t) (expert d v t i) _ (hv t (by omega)) (iter_mem ..)
        (mix_mem d (show t < N by omega) v _ hq)
      have hη := rate_bounds hi
      have hsmall := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hη.1.le
      linarith
    · exact hq i hi

/-- For bounded past feedback the actual weighted prediction belongs to X. -/
theorem prediction_mem (N : ℕ) (v : ℕ → E) {t : ℕ} (ht : t < N)
    (hv : ∀ i < t, ‖v i‖ ≤ 1) : prediction d N v t ∈ d.X :=
  mix_mem d ht v _ (weight_pos d ht.le (by omega) v hv)

private theorem mass {N t : ℕ} (ht : t ≤ N) (hN : 0 < N) (v : ℕ → E)
    (hv : ∀ j < t, ‖v j‖ ≤ 1) : ∑ i ∈ pool N, weights d N v t i = 1 := by
  induction t with
  | zero =>
    have hp := (active_nonempty hN).choose_spec
    have hcard := Finset.card_pos.mpr (show (pool N).Nonempty from
      ⟨_, (active_spec.mp hp).1⟩)
    have hk : ((pool N).card : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
    simp [weights, nsmul_eq_mul, hk]
  | succ t ih =>
    have hprev := ih (by omega) (fun j hj ↦ hv j (by omega))
    let q := weights d N v t
    let S := active N t
    let loss := fun i ↦ ⟪v t, expert d v t i⟫
    have hsub : S ⊆ pool N := filter_subset _ _
    have hpos := active_den (show t < N by omega) q
      (weight_pos d (show t ≤ N by omega) hN v (fun j hj ↦ hv j (by omega)))
    have hm := SharpSpecialist.active_mass S q rate loss hpos.ne'
    have hz := SharpSpecialist.mixture_score S q rate (expert d v t) (v t)
    change ⟪v t, mix d N t v q⟫ = _ at hz
    have hactive : ∑ i ∈ S, weights d N v (t+1) i = ∑ i ∈ S, q i := by
      convert hm using 1
      apply sum_congr rfl
      intro i hi
      simp only [weights, if_pos (show i ∈ active N t from hi), inner_sub_right]
      change q i * (1 + rate i * (⟪v t, mix d N t v q⟫ - loss i)) = _
      rw [hz]
    have hrest : ∑ i ∈ pool N \ S, weights d N v (t+1) i = ∑ i ∈ pool N \ S, q i := by
      apply sum_congr rfl
      intro i hi
      simp only [weights, if_neg (show i ∉ active N t from (mem_sdiff.mp hi).2), q]
    rw [← sum_sdiff hsub, hrest, hactive, sum_sdiff hsub]
    exact hprev

/-- The mixture before local round t only uses vectors from rounds strictly before t. -/
theorem prediction_causal (N t : ℕ) (v w : ℕ → E) (h : ∀ i < t, v i = w i) :
    prediction d N v t = prediction d N w t := by
  have hiter (a : ℕ) (η : ℝ) (m : ℕ) (hm : a+m ≤ t) :
      iter d v a η m = iter d w a η m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [iter, ih (by omega), h (a+m) (by omega)]
  have he (s : ℕ) (hs : s ≤ t) : expert d v s = expert d w s := by
    funext i
    by_cases hi : i.1 ≤ s
    · exact hiter _ _ _ (by omega)
    · simp [expert, Nat.sub_eq_zero_of_le (by omega : s ≤ i.1), iter]
  have hm (s : ℕ) (hs : s ≤ t) (q : Idx → ℝ) : mix d N s v q = mix d N s w q := by
    simp only [mix, he s hs]
  have hw (s : ℕ) (hs : s ≤ t) : weights d N v s = weights d N w s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      funext i
      simp only [weights, ih (by omega), hm s (by omega), he s (by omega), h s (by omega)]
  change mix d N t v _ = _
  rw [hw t le_rfl, hm t le_rfl]
  rfl

/-- Lemma I.1 for the actual pool, projected experts, weights, and predictions.
Only the algorithm's primitive input conditions are assumed. -/
theorem stream_interval (v : ℕ → E) {N a r : ℕ} (hr : 0 < r) (hend : a+r ≤ N)
    (hv : ∀ t < N, ‖v t‖ ≤ 1) {u : E} (hu : u ∈ d.X) :
    (∑ k ∈ range r, ⟪v (a+k), prediction d N v (a+k)-u⟫) ≤
      7 * Real.log (2*N) * Real.sqrt r := by
  let i : Idx := (a, a+r-1)
  have hN : 0 < N := by omega
  have hp : i ∈ pool N := pool_spec.mpr (by dsimp [i]; omega)
  have hlen : length i = r := by dsimp [length, i]; omega
  have ha (k : ℕ) (hk : k < r) : i ∈ active N (a+k) := by
    apply active_spec.mpr
    exact ⟨hp, by simp [i], by dsimp [i]; omega⟩
  have hc (k : ℕ) : expert d v (a+k) i = iter d v a (1/Real.sqrt r) k := by
    simp [expert, hlen, i]
  let q := fun k ↦ weights d N v (a+k) i
  let e := fun k ↦ ⟪v (a+k), prediction d N v (a+k) - expert d v (a+k) i⟫
  let expertScore := fun k ↦ ⟪v (a+k), expert d v (a+k) i-u⟫
  have he (k : ℕ) (hk : k < r) : |e k| ≤ 1 :=
    abs_gain d _ _ _ (hv _ (by omega)) (iter_mem ..)
      (prediction_mem d N v (show a+k < N by omega) (fun j hj ↦ hv j (by omega)))
  have hstep (k : ℕ) (hk : k < r) : q (k+1) = q k * (1 + 1/(2*Real.sqrt r)*e k) := by
    change weights d N v ((a+k)+1) i = _
    simp only [weights, if_pos (ha k hk), q, rate, hlen, prediction, e]
  have hexp : (∑ k ∈ range r, expertScore k) ≤ Real.sqrt r := by
    simpa only [expertScore, hc] using iter_regret d v a r hr (fun k hk ↦ hv _ (by omega)) hu
  have hinit (s : ℕ) (hs : s ≤ a) : weights d N v s i = ((pool N).card : ℝ)⁻¹ := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hn : i ∉ active N s := by
        intro hi
        have := (active_spec.mp hi).2.1
        dsimp [i] at this
        omega
      simp only [weights, if_neg hn, ih (by omega)]
  have hstart : q 0 = ((pool N).card : ℝ)⁻¹ := by simpa [q] using hinit a le_rfl
  have hweight (j : Idx) (hj : j ∈ pool N) : 0 ≤ weights d N v (a+r) j :=
    (weight_pos d hend hN v (fun k hk ↦ hv k (by omega)) j hj).le
  have hstop : q r ≤ 1 := SharpSpecialist.individual_weight_le_one (pool N) hp _
    hweight (mass d hend hN v (fun j hj ↦ hv j (by omega)))
  have hcount : (pool N).card ≤ N^2 := by
    simpa [pow_two] using (card_le_card (filter_subset (fun j : Idx ↦ j.1 ≤ j.2)
      ((range N) ×ˢ (range N))))
  have hM : 0 < (pool N).card := card_pos.mpr ⟨i, hp⟩
  have hs := SharpSpecialist.interval_regret hN hr ((pool N).card:ℝ)
    (by exact_mod_cast hM) (by exact_mod_cast hcount) q e expertScore hstart hstop he hstep hexp
  convert hs using 1
  apply sum_congr rfl
  intro k _
  dsimp only [e, expertScore]
  rw [← inner_add_right]
  congr 1
  abel

end
end CSC2421.SharpLearner
