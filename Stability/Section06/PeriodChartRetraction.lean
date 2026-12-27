import Stability.Section06.PeriodChartPatch

/-! # A single retraction across all cuts of the two curves

Fix the angle and base. On each sheet scale the ordinate by √s
and the radius by the fourth root of s. The curve equation becomes
a quadratic in s. The rationalized positive root is smooth even
where the quadratic coefficient vanishes. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Topology Filter Real

namespace Sheet

def A (k u : ℝ) := 4*k^2*u^4
def B (k v y : ℝ) := y^2 + 4*k*v
def disc (k u v y : ℝ) := B k v y ^ 2 + 4*A k u
def denom (k u v y : ℝ) := B k v y + √(disc k u v y)
def Safe (k u v y : ℝ) := 0 < disc k u v y ∧ 0 < denom k u v y
def scale (k u v y : ℝ) := 2 / denom k u v y

variable {k u v y : ℝ}

theorem fixed (h : curve u v y k) : Safe k u v y ∧ scale k u v y = 1 := by
  have hh : B k v y = 1 - A k u := by
    unfold B A
    rw [h]
    ring
  have ha : 0 < 1 + A k u := by unfold A; positivity
  have hd : disc k u v y = (1 + A k u)^2 := by rw [disc,hh]; ring
  have hn : denom k u v y = 2 := by
    rw [denom,hd,Real.sqrt_sq ha.le,hh]
    ring
  exact ⟨⟨hd.symm ▸ sq_pos_of_pos ha,by rw [hn]; norm_num⟩,by rw [scale,hn]; norm_num⟩

theorem on_curve (h : Safe k u v y) :
    curve u v (y * √(scale k u v y)) (k * scale k u v y) := by
  have hp : 0 < scale k u v y := div_pos (show (0:ℝ) < 2 by norm_num) h.2
  have he := Real.sq_sqrt h.1.le
  have hq : B k v y * scale k u v y + A k u * scale k u v y ^ 2 = 1 := by
    have hn := h.2.ne'
    unfold scale
    field_simp
    unfold denom
    unfold disc at he ⊢
    linear_combination -he
  unfold curve
  rw [mul_pow,Real.sq_sqrt hp.le]
  unfold A B at hq
  linear_combination hq

theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {k u v y : E → ℝ} (hk : ContDiffAt ℝ 2 k z) (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) (hy : ContDiffAt ℝ 2 y z)
    (h : Safe (k z) (u z) (v z) (y z)) :
    ContDiffAt ℝ 2 (fun t => √(scale (k t) (u t) (v t) (y t))) z ∧
    ContDiffAt ℝ 2 (fun t => √(√(scale (k t) (u t) (v t) (y t)))) z := by
  have hd : ContDiffAt ℝ 2 (fun t => disc (k t) (u t) (v t) (y t)) z := by
    unfold disc A B; fun_prop
  have hb : ContDiffAt ℝ 2 (fun t => B (k t) (v t) (y t)) z := by unfold B; fun_prop
  have hn := hb.add (hd.sqrt h.1.ne')
  have hs : ContDiffAt ℝ 2 (fun t => scale (k t) (u t) (v t) (y t)) z :=
    contDiffAt_const.div hn h.2.ne'
  have hpos : 0 < scale (k z) (u z) (v z) (y z) := div_pos (by norm_num) h.2
  exact ⟨hs.sqrt hpos.ne',(hs.sqrt hpos.ne').sqrt (Real.sqrt_pos.mpr hpos).ne'⟩

end Sheet

def s₁ (z : Z) := Sheet.scale (z .radius₁ ^ 4) (z .angle) (z .base) (z .ordinate₁)
def s₂ (z : Z) := Sheet.scale (z .radius₂ ^ 4/4) (z .angle) (z .base) (z .ordinate₂)

def restore (z : Z) : Z
  | .angle => z .angle
  | .base => z .base
  | .radius₁ => z .radius₁ * √(√(s₁ z))
  | .radius₂ => z .radius₂ * √(√(s₂ z))
  | .ordinate₁ => z .ordinate₁ * √(s₁ z)
  | .ordinate₂ => z .ordinate₂ * √(s₂ z)

def Domain := {z : Z | z ∈ Surface ∧
  Sheet.Safe (z .radius₁ ^ 4) (z .angle) (z .base) (z .ordinate₁) ∧
  Sheet.Safe (z .radius₂ ^ 4/4) (z .angle) (z .base) (z .ordinate₂)}

variable {z : Z}

theorem domain_open : IsOpen Domain := by
  have h (k y : Z → ℝ) (hk : Continuous k) (hy : Continuous y) :
      IsOpen {z : Z | Sheet.Safe (k z) (z .angle) (z .base) (y z)} := by
    have hd : Continuous (fun z : Z => Sheet.disc (k z) (z .angle) (z .base) (y z)) := by
      unfold Sheet.disc Sheet.A Sheet.B; fun_prop
    have hn : Continuous (fun z : Z => Sheet.denom (k z) (z .angle) (z .base) (y z)) := by
      unfold Sheet.denom Sheet.B; fun_prop
    exact (isOpen_lt continuous_const hd).inter (isOpen_lt continuous_const hn)
  exact surface_open.inter ((h (fun z => z .radius₁^4) _ (by fun_prop) (continuous_apply _)).inter
    (h (fun z => z .radius₂^4/4) _ (by fun_prop) (continuous_apply _)))

theorem domain_mem (hc : OnCurves z) (hs : z ∈ Surface) : z ∈ Domain :=
  ⟨hs,(Sheet.fixed hc.1).1,(Sheet.fixed hc.2).1⟩

theorem restore_fixed (hc : OnCurves z) : restore z = z := by
  funext i
  cases i <;> simp [restore,s₁,s₂,(Sheet.fixed hc.1).2,(Sheet.fixed hc.2).2]

theorem restore_smooth (h : z ∈ Domain) : ContDiffAt ℝ 2 restore z := by
  have h₁ := Sheet.smooth (z:=z) (k:=fun z => z .radius₁^4) (u:=fun z => z .angle)
    (v:=fun z => z .base) (y:=fun z => z .ordinate₁)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) h.2.1
  have h₂ := Sheet.smooth (z:=z) (k:=fun z => z .radius₂^4/4) (u:=fun z => z .angle)
    (v:=fun z => z .base) (y:=fun z => z .ordinate₂)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) h.2.2
  apply contDiffAt_pi.mpr
  intro i
  cases i
  · simp only [restore]; fun_prop
  · exact (show ContDiffAt ℝ 2 (fun x : Z => x .radius₁) z by fun_prop).mul h₁.2
  · exact (show ContDiffAt ℝ 2 (fun x : Z => x .radius₂) z by fun_prop).mul h₂.2
  · exact (show ContDiffAt ℝ 2 (fun x : Z => x .ordinate₁) z by fun_prop).mul h₁.1
  · exact (show ContDiffAt ℝ 2 (fun x : Z => x .ordinate₂) z by fun_prop).mul h₂.1
  · simp only [restore]; fun_prop

theorem restore_curves (h : z ∈ Domain) : OnCurves (restore z) := by
  have root (s : ℝ) (hs : 0 < s) : √(√s)^4 = s := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hs.le]
  have h₁ : 0 < s₁ z := div_pos (by norm_num) h.2.1.2
  have h₂ : 0 < s₂ z := div_pos (by norm_num) h.2.2.2
  simp only [OnCurves,restore,mul_pow,root _ h₁,root _ h₂,
    show z .radius₂^4*s₂ z/4 = z .radius₂^4/4*s₂ z by ring]
  exact ⟨Sheet.on_curve h.2.1,Sheet.on_curve h.2.2⟩

end Stability.Period.Routing.Chart
