import Plane.PadStability

/-! Adjoining one odd scalar equation. The explicit solution is
defined on the forward half-line. It is used both to lift an arbitrary
base solution and to estimate every solution of the product field.
No uniqueness assumption on the base field is needed. -/
noncomputable section
namespace Stability.OddFlow
open Plane Filter Topology Real Set

variable {m : ℕ}

def field {E : Type} (m : ℕ) (F : E → E) (x : E × Pad.Extra 1) : E × Pad.Extra 1 :=
  (F x.1,fun i => -((x.2 i)^m))

private def rate (m : ℕ) (y : ℝ) : ℝ := ((m-1:ℕ):ℝ) * y^(m-1)
private def exponent (m : ℕ) : ℝ := -(1/((m-1:ℕ):ℝ))

/-- The second formula gives algebraic decay when m is odd and at least
three. Only the forward-time values are used in the flow. -/
def scalar (m : ℕ) (y t : ℝ) :=
  if m = 1 then exp (-t) * y else (1 + rate m y * t)^(exponent m) * y

@[simp] theorem scalar_zero (m : ℕ) (y : ℝ) : scalar m y 0 = y := by
  simp [scalar]

private theorem even_pred (hm : Odd m) : Even (m-1) := by
  obtain ⟨k,hk⟩ := hm
  exact ⟨k,by omega⟩

private theorem rate_nonneg (hm : Odd m) (y : ℝ) : 0 ≤ rate m y :=
  mul_nonneg (Nat.cast_nonneg _) ((even_pred hm).pow_nonneg y)

private theorem rate_pos (hm : Odd m) (hne : m ≠ 1) {y : ℝ} (hy : y ≠ 0) :
    0 < rate m y := by
  have h : 0 < m-1 := by have := hm.pos; omega
  exact mul_pos (Nat.cast_pos.mpr h)
    (lt_of_le_of_ne ((even_pred hm).pow_nonneg y) (pow_ne_zero _ hy).symm)

private theorem exponent_neg (hm : Odd m) (hne : m ≠ 1) : exponent m < 0 := by
  have h : 0 < m-1 := by have := hm.pos; omega
  exact neg_neg_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr h))

private theorem exponent_mul (hm : Odd m) (hne : m ≠ 1) :
    exponent m * (m:ℝ) = exponent m - 1 := by
  have hp : 1 < (m:ℝ) := by
    exact_mod_cast (show 1 < m by have := hm.pos; omega)
  unfold exponent
  rw [Nat.cast_sub hm.pos,Nat.cast_one]
  have hn : (m:ℝ) - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp
  ring

private theorem rate_exponent (hm : Odd m) (hne : m ≠ 1) (y : ℝ) :
    rate m y * exponent m * y = -(y^m) := by
  have hp : 0 < ((m-1:ℕ):ℝ) :=
    Nat.cast_pos.mpr (by have := hm.pos; omega)
  calc
    _ = -(y^(m-1)*y) := by unfold rate exponent; field_simp
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hm.pos]

theorem scalar_deriv (hm : Odd m) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (scalar m y) (-(scalar m y t ^ m)) t := by
  by_cases h : m = 1
  · subst m
    simpa [scalar] using! ((hasDerivAt_id' t).neg.exp.mul_const y)
  have hr := rate_nonneg hm y
  have hb : 0 < 1+rate m y*t := by positivity
  have hd := (((hasDerivAt_id' t).const_mul (rate m y)).const_add 1).rpow_const
    (p := exponent m) (Or.inl hb.ne')
  have he : scalar m y = fun s => (1+rate m y*s)^(exponent m) * y :=
    funext fun _ => ite_eq_right h
  rw [he]
  convert hd.mul_const y using 1
  rw [mul_pow,← Real.rpow_mul_natCast hb.le,exponent_mul hm h,
    ← neg_neg (y^m),← rate_exponent hm h y]
  ring

theorem scalar_le (hm : Odd m) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |scalar m y t| ≤ |y| := by
  unfold scalar
  split
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  rename_i h
  have hb : 1 ≤ 1+rate m y*t := le_add_of_nonneg_right (mul_nonneg (rate_nonneg hm _) ht)
  rw [abs_mul,abs_of_pos (rpow_pos_of_pos (zero_lt_one.trans_le hb) _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (rpow_le_one_of_one_le_of_nonpos hb (exponent_neg hm h).le)

theorem scalar_lt (hm : Odd m) {y t : ℝ} (hy : y ≠ 0) (ht : 0 < t) :
    |scalar m y t| < |y| := by
  unfold scalar
  split
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hy) (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rename_i h
  have hb : 1 < 1+rate m y*t := lt_add_of_pos_right _ (mul_pos (rate_pos hm h hy) ht)
  rw [abs_mul,abs_of_pos (rpow_pos_of_pos (zero_lt_one.trans hb) _)]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hy)
    (rpow_lt_one_of_one_lt_of_neg hb (exponent_neg hm h))

theorem scalar_limit (hm : Odd m) (y : ℝ) : Tendsto (scalar m y) atTop (𝓝 0) := by
  change Tendsto (fun s => scalar m y s) atTop (𝓝 0)
  by_cases h : m = 1
  · subst m
    simpa [scalar] using (tendsto_exp_neg_atTop_nhds_zero.mul_const y)
  by_cases hy : y = 0
  · subst y
    simp [scalar,h]
  have hp := rate_pos hm h hy
  have he := exponent_neg hm h
  have hd := (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hp))
  simpa [Function.comp_def,scalar,h] using hd.mul_const y


def decay (m : ℕ) (w : Pad.Extra 1) (t : ℝ) : Pad.Extra 1 :=
  fun i => scalar m (w i) t

@[simp] theorem decay_zero (m : ℕ) (w : Pad.Extra 1) : decay m w 0 = w := by
  ext i
  simp [decay]

theorem decay_deriv (hm : Odd m) (w : Pad.Extra 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (decay m w) (fun i => -(decay m w t i)^m) t :=
  hasDerivAt_pi.mpr fun _ => scalar_deriv hm _ ht

theorem decay_small (hm : Odd m) (w : Pad.Extra 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖decay m w t‖ ≤ ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (scalar_le hm _ ht).trans (by simpa using norm_le_pi_norm w i)

theorem decay_limit (hm : Odd m) (w : Pad.Extra 1) :
    Tendsto (decay m w) atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun _ => scalar_limit hm _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

theorem lift (hm : Odd m) {x : E} {γ : ℝ → E} (h : ODE.Solves F x γ) (w : Pad.Extra 1) :
    ODE.Solves (field m F) (x,w) (fun t => (γ t,decay m w t)) :=
  ⟨Prod.ext h.1 (decay_zero _ _),fun t ht =>
    (h.2 t ht).prodMk (decay_deriv hm w ht).hasDerivWithinAt⟩

theorem project_eq (hm : Odd m) {x : E × Pad.Extra 1} {γ : ℝ → E × Pad.Extra 1}
    (h : ODE.Solves (field m F) x γ) :
    ODE.Solves F x.1 (Prod.fst ∘ γ) ∧
      ∀ t, 0 ≤ t → (γ t).2 = decay m x.2 t := by
  refine ⟨⟨congrArg Prod.fst h.1,fun t ht =>
    hasFDerivAt_fst.comp_hasDerivWithinAt t (h.2 t ht)⟩,fun t ht => ?_⟩
  let g (w : Pad.Extra 1) : Pad.Extra 1 := fun i => -(w i ^ m)
  have ha : ODE.Solves g x.2 (Prod.snd ∘ γ) :=
    ⟨congrArg Prod.snd h.1,fun s hs => hasFDerivAt_snd.comp_hasDerivWithinAt s (h.2 s hs)⟩
  have hb : ODE.Solves g x.2 (decay m x.2) :=
    ⟨decay_zero _ _,fun _ hs => (decay_deriv hm _ hs).hasDerivWithinAt⟩
  have hl : ContDiff ℝ 1 g :=
    contDiff_pi.mpr fun i => ((contDiff_apply ℝ ℝ i).pow m).neg
  exact ha.unique hb hl.locallyLipschitz ht

theorem project (hm : Odd m) {x : E × Pad.Extra 1} {γ : ℝ → E × Pad.Extra 1}
    (h : ODE.Solves (field m F) x γ) :
    ODE.Solves F x.1 (Prod.fst ∘ γ) ∧
      ∀ t, 0 ≤ t → |(γ t).2 0| ≤ |x.2 0| := by
  obtain ⟨ha,hb⟩ := project_eq hm h
  exact ⟨ha,fun t ht => by rw [hb t ht]; exact scalar_le hm _ ht⟩

theorem basin (hm : Odd m) (F : E → E) (x : E × Pad.Extra 1) :
    ODE.Basin (field m F) x ↔ ODE.Basin F x.1 := by
  constructor
  · rintro ⟨γ,hγ,h⟩
    exact ⟨_,(project hm hγ).1,h.fst_nhds⟩
  rintro ⟨γ,hγ,h⟩
  exact ⟨_,lift hm hγ x.2,h.prodMk_nhds (decay_limit hm _)⟩

theorem ls (hm : Odd m) (F : E → E) : ODE.LS (field m F) ↔ ODE.LS F := by
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hd⟩ := h ε hε
    refine ⟨δ,hδ,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hbound⟩ := hd (x,0) (by simpa [Prod.norm_def,hδ] using hx)
    refine ⟨⟨_,(project hm hγ).1⟩,fun η hη t ht => ?_⟩
    exact (norm_fst_le _).trans_lt (hbound _ (lift hm hη 0) t ht)
  intro h ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  refine ⟨min δ ε,lt_min hδ hε,fun x hx => ?_⟩
  rw [Prod.norm_def,max_lt_iff] at hx
  obtain ⟨⟨γ,hγ⟩,hbound⟩ := hd x.1 (lt_min_iff.mp hx.1).1
  refine ⟨⟨_,lift hm hγ x.2⟩,fun η hη t ht => ?_⟩
  obtain ⟨hu,hv⟩ := project_eq hm hη
  rw [Prod.norm_def,max_lt_iff,hv t ht]
  exact ⟨hbound _ hu t ht,(decay_small hm _ ht).trans_lt (lt_min_iff.mp hx.2).2⟩

theorem las (hm : Odd m) (F : E → E) : ODE.LAS (field m F) ↔ ODE.LAS F := by
  simp only [ODE.LAS,ls hm,basin hm]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨δ,hδ,hd⟩
    exact ⟨δ,hδ,fun x hx => hd (x,0) (by simpa [Prod.norm_def,hδ] using hx)⟩
  rintro ⟨δ,hδ,hd⟩
  refine ⟨δ,hδ,fun x hx => hd _ ?_⟩
  rw [Prod.norm_def] at hx
  exact (max_lt_iff.mp hx).1

theorem gas (hm : Odd m) (F : E → E) : ODE.GAS (field m F) ↔ ODE.GAS F := by
  simp only [ODE.GAS,ls hm,basin hm]
  exact and_congr_right fun _ => ⟨fun h x => h (x,0),fun h x => h x.1⟩

end Stability.OddFlow

namespace Stability.OddFlow
open Plane

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

omit [NormedSpace ℝ E] in
theorem field_eq_zero_iff (hm : Odd m) (x : E × Pad.Extra 1) :
    field m F x = 0 ↔ F x.1 = 0 ∧ x.2 = 0 := by
  rw [Prod.ext_iff]
  simp [field,funext_iff,pow_eq_zero_iff hm.pos.ne']

theorem field_deriv_zero (hm : 1 < m)
    (hf : HasFDerivAt (𝕜 := ℝ) F 0 0) :
    HasFDerivAt (𝕜 := ℝ) (field m F) 0 0 := by
  have h₁ : HasFDerivAt (𝕜 := ℝ) (F ∘ Prod.fst) 0 (0 : E × Pad.Extra 1) := by
    simpa using hf.comp (f := Prod.fst) (0 : E × Pad.Extra 1) hasFDerivAt_fst
  have h₂ : HasFDerivAt (𝕜 := ℝ) (fun x : E × Pad.Extra 1 => fun i => -(x.2 i)^m)
      (ContinuousLinearMap.pi (fun _ : Fin 1 => (0 : (E × Pad.Extra 1) →L[ℝ] ℝ))) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hl := ((ContinuousLinearMap.proj i : Pad.Extra 1 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ E (Pad.Extra 1))).hasFDerivAt (x := 0)
    simpa [zero_pow (by omega : m-1 ≠ 0)] using! (hl.pow m).neg
  simpa using! h₁.prodMk h₂

theorem forward_iff (hm : Odd m) (x : E × Pad.Extra 1) :
    (∃ γ, ODE.Solves (field m F) x γ) ↔ ∃ γ, ODE.Solves F x.1 γ :=
  ⟨fun ⟨_,h⟩ => ⟨_,(project hm h).1⟩,fun ⟨_,h⟩ => ⟨_,lift hm h x.2⟩⟩

/-- A single return forces the added coordinate to be identically zero. -/
theorem return_zero (hm : Odd m) {x : E × Pad.Extra 1} {γ : ℝ → E × Pad.Extra 1}
    (h : ODE.Solves (field m F) x γ) {T : ℝ} (hT : 0 < T) (he : γ T = x) :
    x.2 = 0 ∧ ∀ t, 0 ≤ t → (γ t).2 = 0 := by
  have hh := (project_eq hm h).2
  have hx : x.2 = 0 := by
    ext i
    by_contra hn
    have h₁ : x.2 i = scalar m (x.2 i) T := by
      simpa only [he,decay] using congrFun (hh T hT.le) i
    exact (scalar_lt hm hn hT).ne (congrArg abs h₁.symm)
  exact ⟨hx,fun t ht => by rw [hh t ht,hx]; ext i; simp [decay,scalar]⟩

end Stability.OddFlow
