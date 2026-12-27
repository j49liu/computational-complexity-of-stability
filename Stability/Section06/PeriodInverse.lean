import Stability.Section06.PeriodApproximation

/-! # Inverting the interpolation on smooth data

The inputs below are the smooth quotients by the simple cut functions.
The inverse uses only separated pairs in its denominators. In particular,
even at zeros of an outer factor the fit recovers the assigned quotient. -/
noncomputable section
namespace Stability.Period.Routing

variable {a b c x y z p q₀ : ℝ}

theorem remainder (h : Sep a b) (hp : z-x = a*p) (hq : z-y = b*q₀) :
    z-interpolate a b x y 0 = a*b*both a b p q₀ := by
  unfold interpolate both
  unfold Sep at h
  field_simp
  linear_combination b^2*hp + a^2*hq

theorem fitted {w : ℝ} (h : Sep a b) (g : Sep (a*b) c)
    (hp : z-x = a*p) (hq : z-y = b*q₀) (hw : z = c*w) :
    let t := both (a*b) c (both a b p q₀) w
    fit a b c x y t = z ∧ fitD a b c x y t = w := by
  let t := both (a*b) c (both a b p q₀) w
  have hh := remainder h hp hq
  have he : fitD a b c x y t = w := by
    unfold fitD right t
    rw [show interpolate a b x y 0 = z-a*b*both a b p q₀ by linarith,hw]
    set t₀ := both a b p q₀
    rw [both,← mul_div_assoc,← add_div,div_eq_iff (show 0 < (a*b)^2+c^2 from g).ne']
    ring
  exact ⟨(fit_eq h g x y t).2.2.trans ((congrArg (c*·) he).trans hw.symm),he⟩

structure Factors where
  d : Data
  qFactor : ℝ
  lFactor : ℝ
  posRatio : ℝ
  negRatio : ℝ
  firstPos : ℝ
  firstNeg : ℝ
  secondPos : ℝ
  secondNeg : ℝ

namespace Factors

def freeB (s : Factors) := both (cut s.d) (G s.d)
  (both (plus s.d) (minus s.d) s.posRatio s.negRatio) s.qFactor

def freeJ (s : Factors) := both ((F s.d)^2*(G s.d)^2) (cut s.d)
  (both ((F s.d)^2) ((G s.d)^2)
    (both ((s.d .rp)^2) ((s.d .rm)^2) s.firstPos s.firstNeg)
    (both ((s.d .qp)^2) ((s.d .qm)^2) s.secondPos s.secondNeg)) s.lFactor

def encode (s : Factors) : Data
  | .B => s.freeB
  | .J => s.freeJ
  | i => s.d i

def split (p : Point Output) := splitLeft (p .radius₁) (p .radius₂) (p .ordinate₁) (p .ordinate₂)

/-- Quotient data required before applying the approximation theorem. -/
structure Valid (s : Factors) (p : Point Output) : Prop where
  hF : Sep ((s.d .rp)^2) ((s.d .rm)^2)
  hG : Sep ((s.d .qp)^2) ((s.d .qm)^2)
  ratio : Sep (plus s.d) (minus s.d)
  ratiosG : Sep (cut s.d) (G s.d)
  coords : Sep ((F s.d)^2) ((G s.d)^2)
  separated : Sep ((F s.d)^2*(G s.d)^2) (cut s.d)
  hH : s.d .H ≠ 0
  hQ : s.qFactor ≠ 0
  hJ : s.lFactor ≠ 0
  angle : p .angle = s.d .u
  radius₁ : p .radius₁ = r s.d
  radius₂ : p .radius₂ = G s.d * s.qFactor
  L : split p = cut s.d * s.lFactor
  ratioP : p .radius₂ - s.d .hp * r s.d = plus s.d * s.posRatio
  ratioM : p .radius₂ - (-s.d .hm)*r s.d = minus s.d * s.negRatio
  firstP : split p - (p .radius₂)^2 = (s.d .rp)^2*s.firstPos
  firstM : split p - (-(p .radius₂)^2) = (s.d .rm)^2*s.firstNeg
  secondP : split p - 2*(p .radius₁)^2 = (s.d .qp)^2*s.secondPos
  secondM : split p - (-(2*(p .radius₁)^2)) = (s.d .qm)^2*s.secondNeg

variable {s : Factors} {p : Point Output}

theorem Valid.second (h : s.Valid p) :
    q s.encode = p .radius₂ ∧ Q s.encode = s.qFactor :=
  fitted h.ratio h.ratiosG h.ratioP h.ratioM h.radius₂

theorem Valid.split_recovered (h : s.Valid p) :
    Routing.L s.encode = split p ∧ J s.encode = s.lFactor := by
  have hh := remainder h.hF h.firstP h.firstM
  have hk := remainder h.hG h.secondP h.secondM
  rw [← mul_pow] at hh hk
  unfold Routing.L J targetF targetG
  rw [h.second.1,show r s.encode = p .radius₁ from h.radius₁.symm]
  exact fitted h.coords h.separated hh hk h.L

theorem Valid.admissible (h : s.Valid p) : Admissible s.encode :=
  ⟨h.hF,h.hG,h.ratio,h.ratiosG,h.coords,h.separated,h.hH,
    h.second.2.symm ▸ h.hQ,h.split_recovered.2.symm ▸ h.hJ⟩

theorem Valid.recover (h : s.Valid p) (hc : OnCurves p)
    (hr : p .radius₁ ≠ 0) (hq : p .radius₂ ≠ 0) (hl : split p ≠ 0) :
    reconstruct s.encode = p := by
  let x := s.encode
  have ha : Admissible x := h.admissible
  have h₀ : x .u = p .angle := h.angle.symm
  have h₁ : r x = p .radius₁ := h.radius₁.symm
  have h₂ : q x = p .radius₂ := h.second.1
  have h₃ : Routing.L x = split p := h.split_recovered.1
  have hd : D x = splitRight (p .radius₁) (p .radius₂) (p .ordinate₁) (p .ordinate₂) := by
    apply mul_left_cancel₀ hl
    conv => lhs; rw [← h₃,ha.product,h₁,h₂,h₀]
    exact (split_identity hc.1 hc.2).symm
  have hy := ha.y_eq
  have hz := ha.z_eq
  rw [h₃,hd,h₂] at hy
  rw [h₃,hd,h₁] at hz
  unfold split splitLeft splitRight at hy hz
  have h₄ : y x = p .ordinate₁ := by
    apply mul_left_cancel₀ (show 2*(p .radius₂)^2 ≠ 0 by positivity)
    linarith
  have h₅ : z x = p .ordinate₂ := by
    apply mul_left_cancel₀ (show 4*(p .radius₁)^2 ≠ 0 by positivity)
    linarith
  have hv : v x = p .base := by
    rw [v,h₀,h₁,h₂,h₄,h₅]
    exact recoverV_of_curves hc.1 hc.2 (by positivity)
  funext i
  cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₄
  · exact h₅
  · exact hv

end Factors
end Stability.Period.Routing
