import SharpUpper

/-! Transfer the physical upper guarantee from normalized actions and feedback to original
Euclidean units. The raw fee for movement into round t is λ(t). -/

namespace CSC2421.SharpRescale

open Finset SharpTrajectory SimultaneousPartition SharpController SharpWindow
open scoped RealInnerProductSpace Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Primitive Euclidean decision data and a positive diameter bound, in the original units. -/
structure RawDomain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Set E
  start : E
  start_mem : start ∈ X
  compact : IsCompact X
  convex : Convex ℝ X
  diameter : ℝ
  diameter_pos : 0 < diameter
  bound : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ diameter

variable (d : RawDomain E)

/-- Divide every point in the original domain by D. -/
def normalized : SharpLearner.Domain E where
  X := (fun x : E ↦ d.diameter⁻¹ • x) '' d.X
  start := d.diameter⁻¹ • d.start
  start_mem := ⟨_, d.start_mem, rfl⟩
  compact := d.compact.image (continuous_const.smul continuous_id)
  convex := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, d.convex hx hy ha hb hab, ?_⟩
    simp only [smul_add, smul_comm d.diameter⁻¹ a, smul_comm d.diameter⁻¹ b]
  diam := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr d.diameter_pos),
      ← div_eq_inv_mul, div_le_one d.diameter_pos]
    exact d.bound x hx y hy

def fees (G : ℝ) (p : ℕ → ℝ) (t : ℕ) := p t / G

def gradients (G : ℝ) (g : ℕ → E) (t : ℕ) := G⁻¹ • g t

def losses (G : ℝ) (f : ℕ → E → ℝ) (t : ℕ) (x : E) := f t (d.diameter • x) / (d.diameter*G)

/-- The decision of Algorithm 3 expressed in the original action units. -/
def decision (T : ℕ) (G : ℝ) (p : ℕ → ℝ) (g : ℕ → E) (t : ℕ) : E :=
  d.diameter • action (normalized d) T (fees G p) (gradients G g) t

/-- Scaling the prices preserves each decision of the forward block rule. -/
theorem same_block_start (G : ℝ) (hG : 0 < G) (p : ℕ → ℝ) (t : ℕ) :
    blockStart 1 (fees G p) t = blockStart G p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [blockStart_succ]
    have hc : cutAfter 1 (fees G p) t ↔ cutAfter G p t := by
      simp only [cutAfter, fees, blockLength, ih, one_mul, div_lt_iff₀ hG, mul_comm G]
    simp only [hc, ih]

def rawEnergy (T a b : ℕ) (G : ℝ) (p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ (range T).filter (endsBlock T G p),
    (((sourceBlock G p i ∩ Ico a b).card : ℝ)^2)

theorem same_energy (T a b : ℕ) (G : ℝ) (hG : 0 < G) (p : ℕ → ℝ) :
    fragmentEnergy T a b (fees G p) = rawEnergy T a b G p := by
  have hc (i : ℕ) : cutAfter 1 (fees G p) i ↔ cutAfter G p i := by
    simp only [cutAfter, fees, blockLength, same_block_start G hG p i, one_mul,
      div_lt_iff₀ hG, mul_comm G]
  have he : endsBlock T 1 (fees G p) = endsBlock T G p := by
    funext i
    exact propext (by simp only [endsBlock, hc])
  simp only [fragmentEnergy, ends, he, fragment, sourceBlock,
    same_block_start G hG p, rawEnergy]

private theorem grad_norm {G : ℝ} (hG : 0 < G) (g : ℕ → E) {t : ℕ} (h : ‖g t‖ ≤ G) :
    ‖gradients G g t‖ ≤ 1 := by
  simpa only [gradients, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG),
    ← div_eq_inv_mul, div_le_one hG] using h

private theorem score_scale (G : ℝ) (hG : 0 < G) (g x u : E) :
    ⟪g, d.diameter • x-u⟫ =
      (d.diameter*G)*⟪G⁻¹ • g, x-d.diameter⁻¹ • u⟫ := by
  simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left]
  field_simp [d.diameter_pos.ne',hG.ne']
  ring

/-- Scaled decisions are feasible in the original domain. -/
theorem decision_mem {T : ℕ} (hT : 0 < T) {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (g : ℕ → E) (hg : ∀ t < T, ‖g t‖ ≤ G) (t : ℕ) :
    decision d T G p g t ∈ d.X := by
  obtain ⟨x,hx,he⟩ := action_mem (normalized d) hT (fees G p)
    (fun j ↦ div_nonneg (hp j) hG.le) (gradients G g) (fun j hj ↦ grad_norm hG g (hg j hj)) t
  simpa [decision, ← he, smul_smul, d.diameter_pos.ne'] using hx

/-- The original-unit prediction is independent of current and future feedback. -/
theorem decision_causal (T : ℕ) (G : ℝ) (p : ℕ → ℝ) (g h : ℕ → E) (t : ℕ)
    (hh : ∀ i < t, g i = h i) :
    decision d T G p g t = decision d T G p h t := by
  unfold decision
  congr 1
  apply action_causal
  intro i hi
  simp only [gradients, hh i hi]

/-- Regret from the actual physical decisions, actual losses, actual fees, in original units. -/
def rawRegret (a b : ℕ) (p : ℕ → ℝ) (x : ℕ → E) (f : ℕ → E → ℝ) (u : E) : ℝ :=
  (∑ t ∈ Ico a b, (f t (x t)-f t u)) +
    ∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖

theorem regret_scale {T a b : ℕ} {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ)
    (g : ℕ → E) (f : ℕ → E → ℝ) (u : E) :
    rawRegret a b p (decision d T G p g) f u =
      (d.diameter*G)*windowRegret a b (fifth T) (Real.sqrt T) (fees G p)
        (targets (normalized d) T (fees G p) (gradients G g)) (d.diameter⁻¹ • u) (losses d G f) := by
  let z := targets (normalized d) T (fees G p) (gradients G g)
  let y := action (normalized d) T (fees G p) (gradients G g)
  let D := d.diameter
  have hD : 0 < D := d.diameter_pos
  change (∑ t ∈ Ico a b, (f t (D • y t)-f t u)) +
      (∑ t ∈ Ico a (b-1), p (t+1)*‖D • y (t+1)-D • y t‖) =
      (D*G)*((∑ t ∈ Ico a b, (losses d G f t (y t) - losses d G f t (D⁻¹ • u))) +
      (∑ t ∈ Ico a (b-1), fees G p (t+1)*‖y (t+1)-y t‖))
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t _
    change _ = (D*G)*(f t (D • y t)/(D*G)-f t (D • (D⁻¹ • u))/(D*G))
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
    field_simp
  · apply sum_congr rfl
    intro t _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hD]
    dsimp only [fees]
    field_simp
    ring

/-- The loss-plus-movement regret bound of the actual unnormalized run, for each comparator and
every nonempty physical window, with the true raw-price partition. -/
theorem physical_upper (T a b : ℕ) (hab : a < b) (hbT : b ≤ T)
    (G : ℝ) (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (g : ℕ → E) (hg : ∀ t < T, ‖g t‖ ≤ G) (f : ℕ → E → ℝ) (u : E) (hu : u ∈ d.X)
    (hsub : ∀ t ∈ Ico a b, f t (decision d T G p g t)-f t u ≤ ⟪g t, decision d T G p g t-u⟫) :
    rawRegret a b p (decision d T G p g) f u ≤
      SharpUpper.upperConstant * fifth T * (d.diameter * G) * Real.sqrt (rawEnergy T a b G p) := by
  let y := action (normalized d) T (fees G p) (gradients G g)
  have hv : ∀ t < T, ‖gradients G g t‖ ≤ 1 := fun t ht ↦ grad_norm hG g (hg t ht)
  have hdg : 0 < d.diameter * G := mul_pos d.diameter_pos hG
  have hs (t : ℕ) (ht : t ∈ Ico a b) :
      losses d G f t (y t) - losses d G f t (d.diameter⁻¹ • u) ≤
      ⟪gradients G g t, y t-d.diameter⁻¹ • u⟫ := by
    unfold losses
    rw [smul_smul, mul_inv_cancel₀ d.diameter_pos.ne', one_smul, ← sub_div, div_le_iff₀ hdg]
    have h := hsub t ht
    change f t (d.diameter • y t)-f t u ≤ ⟪g t,d.diameter • y t-u⟫ at h
    rw [score_scale d G hG] at h
    simpa only [gradients, mul_comm (d.diameter*G)] using h
  have h := SharpUpper.physical_upper (normalized d) hab hbT (fees G p)
    (fun t ↦ div_nonneg (hp t) hG.le) (gradients G g) hv (losses d G f) _
    ⟨u, hu, rfl⟩ hs
  rw [same_energy T a b G hG p] at h
  rw [regret_scale d hG]
  exact (mul_le_mul_of_nonneg_left h hdg.le).trans_eq (by ring)

/-- An original-unit feedback oracle, evaluated only after the current decision. Values off the
domain and after the horizon are replaced by zero. -/
def history (T : ℕ) (G : ℝ) (p : ℕ → ℝ) (reply : ℕ → E → E) : ℕ → ℕ → E
  | 0 => fun _ ↦ 0
  | t+1 => fun i ↦
    let previous := history T G p reply t
    let x := decision d T G p previous t
    if i=t then (if t<T ∧ x∈d.X then reply t x else 0) else previous i

def trace (T : ℕ) (G : ℝ) (p : ℕ → ℝ) (reply : ℕ → E → E) (t : ℕ) : E :=
  history d T G p reply (t+1) t

private theorem trace_history (T : ℕ) (G : ℝ) (p : ℕ → ℝ) (reply : ℕ → E → E)
    {i t : ℕ} (hi : i < t) : history d T G p reply t i = trace d T G p reply i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : i=t
    · subst i; rfl
    · simp only [history, if_neg he, ih (by omega)]

/-- A single original-unit trajectory serves all windows and comparators, interacting
recursively with an arbitrary bounded subgradient oracle on feasible decisions. -/
theorem oracle_upper (T : ℕ) (G : ℝ) (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (f : ℕ → E → ℝ) (reply : ℕ → E → E)
    (hg : ∀ t < T, ∀ x ∈ d.X, ‖reply t x‖ ≤ G ∧
      ∀ u ∈ d.X, f t x-f t u ≤ ⟪reply t x, x-u⟫) :
    let v := trace d T G p reply
    let x := decision d T G p v
    (∀ t < T, x t ∈ d.X ∧ v t = reply t (x t)) ∧
    ∀ a b, a < b → b ≤ T → ∀ u ∈ d.X,
      rawRegret a b p x f u ≤ SharpUpper.upperConstant * fifth T * (d.diameter * G) *
        Real.sqrt (rawEnergy T a b G p) := by
  intro v x
  have act (t : ℕ) : decision d T G p (history d T G p reply t) t = x t :=
    decision_causal d T G p _ _ t (fun _ hi ↦ trace_history d T G p reply hi)
  have oracle (t : ℕ) : v t = if t<T ∧ x t∈d.X then reply t (x t) else 0 := by
    simp only [v, trace, history, if_pos rfl, act t, if_true]
  have hv (t : ℕ) (ht : t<T) : ‖v t‖ ≤ G := by
    rw [oracle]
    split
    next hx => exact (hg t ht _ hx.2).1
    next => simpa using hG.le
  have feasible (t : ℕ) (ht : t<T) : x t ∈ d.X := decision_mem d (by omega) hG p hp v hv t
  have received (t : ℕ) (ht : t<T) : v t = reply t (x t) := by rw [oracle, if_pos ⟨ht,feasible t ht⟩]
  refine ⟨fun t ht ↦ ⟨feasible t ht, received t ht⟩, ?_⟩
  intro a b hab hbT u hu
  apply physical_upper d T a b hab hbT G hG p hp v hv f u hu
  intro t ht
  have htT := (mem_Ico.mp ht).2.trans_le hbT
  change f t (x t)-f t u ≤ ⟪v t,x t-u⟫
  rw [received t htT]
  exact (hg t htT (x t) (feasible t htT)).2 u hu

end
end CSC2421.SharpRescale
