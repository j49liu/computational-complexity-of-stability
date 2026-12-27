import Mathlib

/-! # Resonance of two complex oscillators

The coefficient at index n multiplies z^(n+1). We sample a resonant
solution at full periods of the slow rotation. At those times every
other summand vanishes exactly. -/
noncomputable section
namespace Stability.Resonance
open Complex Filter

def rotation (ω t : ℝ) := Complex.exp (↑(ω*t) * I)

@[simp] theorem norm_rotation (ω t : ℝ) : ‖rotation ω t‖ = 1 :=
  norm_exp_ofReal_mul_I _

@[simp] theorem rotation_zero (ω : ℝ) : rotation ω 0 = 1 := by simp [rotation]

theorem rotation_deriv (ω t : ℝ) :
    HasDerivAt (rotation ω) (rotation ω t * (ω * I)) t := by
  unfold rotation
  simpa using ((((hasDerivAt_id' t).const_mul ω).ofReal_comp).mul_const I).cexp

def kernel (ω t : ℝ) : ℂ :=
  if ω = 0 then t else (rotation ω t - 1)/(ω * I)

@[simp] theorem kernel_zero (ω : ℝ) : kernel ω 0 = 0 := by simp [kernel]

theorem kernel_deriv (ω t : ℝ) : HasDerivAt (kernel ω) (rotation ω t) t := by
  unfold kernel
  by_cases h : ω = 0
  · subst ω
    simpa [rotation] using (hasDerivAt_id' t).ofReal_comp
  · have hp : (ω:ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr h) I_ne_zero
    simpa [h,hp] using ((rotation_deriv ω t).sub_const 1).div_const (ω * I)

theorem kernel_bound {ω : ℝ} (h : ω ≤ -1/2) (t : ℝ) : ‖kernel ω t‖ ≤ 4 := by
  have hn : ω < 0 := by linarith
  rw [kernel, ite_eq_right hn.ne, norm_div,norm_mul,norm_I,mul_one,norm_real,
    Real.norm_eq_abs,abs_of_neg hn,div_le_iff₀ (by linarith : 0 < -ω)]
  have hb := norm_sub_le (rotation ω t) 1
  rw [norm_rotation,norm_one] at hb
  linarith

def freq (z : ℂ) (n : ℕ) : ℝ := ↑(n+1) * ‖z‖^2 - 1
def driver (z : ℂ) (t : ℝ) := z * rotation (‖z‖^2) t
def response (a : ℕ → ℂ) (z w : ℂ) (t : ℝ) :=
  rotation 1 t * (w + ∑' n, (a n * z^(n+1)) * kernel (freq z n) t)

def Stable (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z w : ℂ, ‖z‖ < δ → ‖w‖ < δ →
    ∀ t : ℝ, 0 ≤ t → ‖driver z t‖ < ε ∧ ‖response a z w t‖ < ε

@[simp] theorem norm_driver (z : ℂ) (t : ℝ) : ‖driver z t‖ = ‖z‖ := by
  simp [driver]

def field (a : ℕ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (I * ↑(‖p.1‖^2) * p.1, I * p.2 + ∑' n, a n * p.1^(n+1))

theorem equilibrium (a : ℕ → ℂ) (p : ℂ × ℂ) : field a p = 0 ↔ p = 0 := by
  rcases p with ⟨z,w⟩
  simp only [field, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hz,hw⟩
    have he : z = 0 := by simpa [I_ne_zero] using hz
    subst z
    exact ⟨rfl,by simpa [I_ne_zero] using hw⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem mode (t : ℝ) (z : ℂ) (n : ℕ) :
    rotation 1 t * rotation (freq z n) t = (rotation (‖z‖^2) t)^(n+1) := by
  rw [rotation,rotation,rotation,← Complex.exp_add,← Complex.exp_nat_mul]
  congr 1
  unfold freq
  push_cast
  ring

/-- A bound on one circle suffices to differentiate the series for
the corresponding initial point on the whole real time axis. -/
theorem solves {a : ℕ → ℂ} {z : ℂ} (ha : Summable fun n => ‖a n * z^(n+1)‖)
    (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => (driver z s,response a z w s))
      (field a (driver z t,response a z w t)) t := by
  have ht := hasDerivAt_tsum (g := fun n s => a n * z^(n+1) * kernel (freq z n) s)
    (g' := fun n s => a n * z^(n+1) * rotation (freq z n) s)
    (y₀ := (0:ℝ)) ha (fun n s => (kernel_deriv _ s).const_mul _)
    (by intro n s; simp only [norm_mul, norm_rotation, mul_one]; exact le_rfl)
    (by simp) t
  have hz : HasDerivAt (driver z) (I * ↑(‖driver z t‖^2) * driver z t) t := by
    rw [norm_driver]
    convert! (rotation_deriv (‖z‖^2) t).const_mul z using 1
    unfold driver
    ring
  apply hz.prodMk
  convert! (rotation_deriv 1 t).mul (ht.const_add w) using 1
  simp only [response,ofReal_one,one_mul,← tsum_mul_left]
  congr 1
  · ring
  · apply tsum_congr
    intro n
    rw [driver,mul_pow,← mode]
    ring


theorem initial (a : ℕ → ℂ) (z w : ℂ) :
    (driver z 0,response a z w 0) = (z,w) := by simp [driver,response]

theorem finite_stable {a : ℕ → ℂ} (ha : (Function.support a).Finite) : Stable a := by
  classical
  let s := ha.toFinset
  obtain ⟨M,hM⟩ := ha.bddAbove
  let f : ℝ → ℝ := fun r => ∑ n ∈ s, ‖a n‖ * r^(n+1) * 4
  intro ε hε
  have h : ∀ᶠ r : ℝ in nhds 0, r < ε ∧ r + f r < ε ∧ ↑(M+1) * r^2 < (1:ℝ)/2 := by
    have hf : Continuous f := by unfold f; fun_prop
    have h0 : f 0 = 0 := by simp [f]
    exact (gt_mem_nhds hε).and
      (((continuous_id.add hf).continuousAt.eventually
        (gt_mem_nhds (by simpa [h0] using hε))).and
      ((show Continuous (fun r : ℝ => ↑(M+1)*r^2) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro z w hz hw t _
  let r := max ‖z‖ ‖w‖
  have hr : 0 ≤ r := le_trans (norm_nonneg z) (le_max_left _ _)
  have hm : r ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr]
    exact max_lt hz hw
  obtain ⟨h1,h2,h3⟩ := hball hm
  refine ⟨by rw [norm_driver]; exact lt_of_le_of_lt (le_max_left _ _) h1,?_⟩
  rw [response,norm_mul,norm_rotation,one_mul]
  rw [tsum_eq_sum (s := s) (by
    intro n hn
    have he : a n = 0 := by simpa [s,Function.support] using hn
    rw [he,zero_mul,zero_mul])]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans
    (add_le_add (le_max_right _ _) ((norm_sum_le _ _).trans ?_))) h2
  apply Finset.sum_le_sum
  intro n hn
  have hn' : (↑(n+1) : ℝ) ≤ ↑(M+1) := by
    exact_mod_cast Nat.succ_le_succ (hM (ha.mem_toFinset.mp hn))
  have hω : freq z n ≤ -1/2 := by
    have hh := mul_le_mul hn' (pow_le_pow_left₀ (norm_nonneg z)
      (show ‖z‖ ≤ r from le_max_left _ _) 2) (sq_nonneg _) (by positivity)
    unfold freq
    linarith
  rw [norm_mul,norm_mul,norm_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) _) (norm_nonneg _))
    (kernel_bound hω t) (norm_nonneg _) (by positivity)

def sample (N k : ℕ) : ℝ := ↑(N+1)*k*(2*Real.pi)

theorem whole_period (n : ℕ) : rotation 1 (n*(2*Real.pi)) = 1 := by
  rw [rotation,one_mul]
  push_cast
  rw [mul_assoc,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem sample_rotation {z : ℂ} {N : ℕ} (hr : ↑(N+1) * ‖z‖^2 = 1)
    (k n : ℕ) : rotation (freq z n) (sample N k) = 1 := by
  have h1 : rotation 1 (sample N k) = 1 := by
    simpa [sample] using whole_period ((N+1)*k)
  have h2 : rotation (‖z‖^2) (sample N k) = 1 := by
    have he : ‖z‖^2 * sample N k = k*(2*Real.pi) := by
      unfold sample
      linear_combination (k*(2*Real.pi))*hr
    simpa only [rotation,he,one_mul] using whole_period k
  simpa only [h1,h2,one_mul,one_pow] using mode (sample N k) z n

theorem sample_norm (a : ℕ → ℂ) {z : ℂ} {N : ℕ} (hr : ↑(N+1) * ‖z‖^2 = 1)
    (k : ℕ) : ‖response a z 0 (sample N k)‖ =
      ‖a N * z^(N+1)‖ * sample N k := by
  rw [response,norm_mul,norm_rotation,one_mul,zero_add]
  rw [tsum_eq_single N (by
    intro n hn
    have he : freq z n ≠ 0 := by
      intro he
      have hg := mul_right_cancel₀ (show ‖z‖^2 ≠ 0 from right_ne_zero_of_mul_eq_one hr)
        ((sub_eq_zero.mp he).trans hr.symm)
      exact hn (Nat.succ.inj (Nat.cast_injective (R := ℝ) hg))
    simp [kernel,he,sample_rotation hr])]
  have he : freq z N = 0 := sub_eq_zero.mpr hr
  have ht : 0 ≤ sample N k := by unfold sample; positivity
  simp [kernel,he,abs_of_nonneg ht]


/-- The sampled amplitudes are unbounded at each active resonance. -/
theorem unbounded {a : ℕ → ℂ} {N : ℕ} (ha : a N ≠ 0)
    {z : ℂ} (hr : ↑(N+1)*‖z‖^2 = 1) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ B < ‖response a z 0 t‖ := by
  have hz : z ≠ 0 := by intro h; simp [h] at hr
  have hnorm : 0 < ‖a N*z^(N+1)‖ := norm_pos_iff.mpr (mul_ne_zero ha (pow_ne_zero _ hz))
  have hp : 0 < ‖a N*z^(N+1)‖ * ↑(N+1) * (2*Real.pi) := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt
    (B / (‖a N*z^(N+1)‖ * ↑(N+1) * (2*Real.pi)))
  refine ⟨sample N k,by unfold sample; positivity,?_⟩
  rw [sample_norm a hr]
  unfold sample
  linarith [(div_lt_iff₀ hp).mp hk]

theorem stable_iff (a : ℕ → ℂ) : Stable a ↔ (Function.support a).Finite := by
  refine ⟨fun hs => ?_,finite_stable⟩
  by_contra hi
  obtain ⟨δ,hδ,h⟩ := hs 1 zero_lt_one
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ^2)
  obtain ⟨N,hN,hMN⟩ := Set.Infinite.exists_gt hi M
  have hp : 0 < (↑(N+1) : ℝ) := by positivity
  let z : ℂ := ↑(Real.sqrt (1 / ↑(N+1)))
  have hz : ‖z‖^2 = 1 / ↑(N+1) := by
    simp [z,Real.sq_sqrt (show 0 ≤ (↑N+1:ℝ) by positivity)]
  have hz' : ‖z‖ < δ := by
    have hlt : 1/δ^2 < (↑(N+1) : ℝ) :=
      hM.trans (by exact_mod_cast Nat.lt_succ_of_lt hMN)
    have hsq := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hlt
    have hlt' := (div_lt_iff₀ hp).mpr (by linarith : 1 < δ^2*↑(N+1))
    nlinarith
  have hr : ↑(N+1)*‖z‖^2 = 1 := by rw [hz]; field_simp
  obtain ⟨t,ht,he⟩ := unbounded hN hr 1
  exact (h z 0 hz' (by simpa using hδ) t ht).2.not_ge he.le

/-- Stage index n corresponds to the degree n+1. -/
def coefficients (active : ℕ → Prop) [DecidablePred active] (n : ℕ) : ℂ :=
  if active n then (1/(2:ℂ))^((n+1)^2) else 0

theorem stages (active : ℕ → Prop) [DecidablePred active] :
    Stable (coefficients active) ↔ {n | active n}.Finite := by
  rw [stable_iff]
  have he : Function.support (coefficients active) = {n | active n} := by
    ext n
    by_cases h : active n <;> simp [Function.support,coefficients,h]
  rw [he]

theorem majorant (active : ℕ → Prop) [DecidablePred active] (z : ℂ) :
    Summable fun n => ‖coefficients active n * z^(n+1)‖ := by
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (2*‖z‖) (by norm_num : (1:ℝ) < 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop M] with n hn
  by_cases h : active n
  · rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,norm_pow,coefficients,ite_eq_left h,
      norm_pow,norm_div,norm_one,Complex.norm_ofNat, sq (n+1),pow_mul,← mul_pow]
    have hlt : (1/2:ℝ)^(n+1)*‖z‖ ≤ 1/2 := by
      rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
      have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ_of_le hn)
      have hh : 2 * ‖z‖ < (2:ℝ) ^ (n+1) := hM.trans_le hle
      linarith only [hh]
    exact (pow_le_pow_left₀ (by positivity) hlt (n+1)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
  · simp [coefficients,h]


private theorem constant_norm {z : ℝ → ℂ} {ω : ℝ → ℝ}
    (h : ∀ t, HasDerivAt z (I * ω t * z t) t) (t : ℝ) :
    ‖z t‖^2 = ‖z 0‖^2 := by
  have hd (s : ℝ) : HasDerivAt (fun r => ‖z r‖^2) 0 s := by
    convert! (h s).norm_sq using 1
    rw [real_inner_eq_re_inner ℂ, ← smul_eq_mul (I * ↑(ω s)) (z s),inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp
    right
    rw [← Complex.ofReal_pow,Complex.ofReal_im]
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0

private theorem unique_first {z y : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (I * ↑(‖z t‖^2) * z t) t)
    (hy : ∀ t, HasDerivAt y (I * ↑(‖y t‖^2) * y t) t)
    (hi : z 0 = y 0) : z = y := by
  have hd (t : ℝ) : HasDerivAt (fun r => z r - y r) (I * ↑(‖z 0‖^2) * (z t-y t)) t := by
    convert! (hz t).sub (hy t) using 1
    rw [constant_norm (ω := fun r => ‖z r‖^2) hz t,
      constant_norm (ω := fun r => ‖y r‖^2) hy t,hi,mul_sub]
  funext t
  have he := constant_norm (ω := fun _ => ‖z 0‖^2) hd t
  simpa [hi,sub_eq_zero] using he

theorem unique (a : ℕ → ℂ) {p q : ℝ → ℂ × ℂ}
    (hp : ∀ t, HasDerivAt p (field a (p t)) t)
    (hq : ∀ t, HasDerivAt q (field a (q t)) t)
    (hi : p 0 = q 0) : p = q := by
  let fst := ContinuousLinearMap.fst ℝ ℂ ℂ
  let snd := ContinuousLinearMap.snd ℝ ℂ ℂ
  have he : (fun r => (p r).1) = (fun r => (q r).1) :=
    unique_first (fun t => fst.hasFDerivAt.comp_hasDerivAt t (hp t))
      (fun t => fst.hasFDerivAt.comp_hasDerivAt t (hq t)) (by rw [hi])
  have hd (t : ℝ) : HasDerivAt (fun r => (p r).2-(q r).2)
      (I * (↑(1:ℝ)) * ((p t).2-(q t).2)) t := by
    have ht : (p t).1 = (q t).1 := congrFun he t
    convert! (snd.hasFDerivAt.comp_hasDerivAt t (hp t)).sub
      (snd.hasFDerivAt.comp_hasDerivAt t (hq t)) using 1
    simp [snd,field,ht,mul_sub]
  funext t
  refine Prod.ext (congrFun he t) ?_
  have hh := constant_norm (ω := fun _ => 1) hd t
  simpa [hi,sub_eq_zero] using hh


/-- Global solutions through every point are unique. -/
theorem complete (active : ℕ → Prop) [DecidablePred active] (x : ℂ × ℂ) :
    ∃! p : ℝ → ℂ × ℂ, p 0 = x ∧
      ∀ t, HasDerivAt p (field (coefficients active) (p t)) t := by
  rcases x with ⟨z,w⟩
  refine ⟨fun s => (driver z s,response (coefficients active) z w s),
    ⟨initial _ _ _,solves (majorant active z) w⟩,?_⟩
  intro q hq
  exact unique _ hq.2 (solves (majorant active z) w) (hq.1.trans (initial _ _ _).symm)

/-- LS in the product norm, quantified over solutions of the differential equation. -/
def LyapunovStable (F : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ → ℂ × ℂ,
    ‖p 0‖ < δ → (∀ s, HasDerivAt p (F (p s)) s) → ∀ t : ℝ, 0 ≤ t → ‖p t‖ < ε

theorem stability (active : ℕ → Prop) [DecidablePred active] :
    LyapunovStable (field (coefficients active)) ↔ {n | active n}.Finite := by
  rw [← stages]
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hh⟩ := h ε hε
    refine ⟨δ,hδ,?_⟩
    intro z w hz hw t ht
    have hm := hh (fun s => (driver z s,response (coefficients active) z w s))
      (by rw [initial,Prod.norm_def]; exact max_lt hz hw) (solves (majorant active z) w) t ht
    rw [Prod.norm_def] at hm
    exact max_lt_iff.mp hm
  · intro h ε hε
    obtain ⟨δ,hδ,hh⟩ := h ε hε
    refine ⟨δ,hδ,?_⟩
    intro p hp hsol t ht
    have he : p = fun s => (driver (p 0).1 s,response (coefficients active) (p 0).1 (p 0).2 s) :=
      unique _ hsol (solves (majorant active _) _) (initial _ _ _).symm
    rw [Prod.norm_def,max_lt_iff] at hp
    rw [congrFun he t,Prod.norm_def,max_lt_iff]
    exact hh _ _ hp.1 hp.2 t ht

end Stability.Resonance
