import Stability.AppendixC.SlitSpace

/-! # Removing the singularities of the physical field

First multiply P and g by D⁸. Multiplication by s³D¹² in each
component of the physical field then leaves only nonnegative powers
of s and D. The resulting field agrees at the origin as well.
-/

noncomputable section
namespace Stability.Slit.Space
open scoped ComplexConjugate
open Complex (I)

def clearP (C : ℝ) (x : E) : ℝ :=
  let X := const x
  (-(X.s 0 * X.L 0)^8) - X.s 0^2 * X.D 0^8 +
    C * (X.s 0 * X.L 0)^4 * x.2.2^2 * X.s 0 * X.D 0^3

def clearG (C : ℝ) (x : E) : ℂ :=
  ((2*clearP C x : ℝ) : ℂ) + I * ((const x).D 0 : ℂ)^8

def clearV (C : ℝ) (x : E) : ℂ :=
  let X := const x
  (X.s 0 : ℂ)^2 * (X.D 0 : ℂ)^4 * X.L 0 * clearG C x

def clearM (C : ℝ) (F : ℂ → ℂ) (x : E) : ℂ :=
  let X := const x
  ((X.s 0 : ℂ) * (X.D 0 : ℂ)^4 +
    (X.s 0 : ℂ)^4 * X.L 0 * X.A 0 * conj (X.ζ 0)) * clearG C x * x.2.1 +
  (X.s 0 : ℂ)^2 * (X.D 0 : ℂ)^3 * X.L 0 * clearG C x * (1-I*F (X.ζ 0)) * x.2.2

def clearMu (C : ℝ) (F : ℂ → ℂ) (x : E) : ℝ :=
  let X := const x
  (X.s 0^3 + X.s 0^2 * X.L 0) * X.D 0^4 * clearP C x -
    inner ℝ x.2.1 (clearM C F x)

def cleared (C : ℝ) (F : ℂ → ℂ) (x : E) : E :=
  (clearV C x / 2 * x.1,
    clearMu C F x • x.2.1 + (const x).A 0 • clearM C F x,
    clearMu C F x * x.2.2)

private theorem cancelP (C s L T D : ℝ) (hD : D ≠ 0) :
    -(s*L)^8 - s^2*D^8 + C*(s*L)^4*T^2*s*D^3 =
      D^8 * (-(s*L/D)^8 - s^2 + C*(s*L/D)^4*(T^2/D)*s) := by
  field_simp

private theorem cancelV (s D L g : ℂ) (hs : s ≠ 0) :
    s^2 * D^4 * L * (D^8*g) = s^3 * D^12 * (L/s*g) := by
  field_simp

private theorem cancelM (s D L A g z y w t : ℂ) (hs : s ≠ 0) (hd : D ≠ 0) :
    (s*D^4 + s^4*L*A*z) * (D^8*g) * y + s^2 * D^3 * L * (D^8*g) * w * t =
    s^3*D^12 * (g * (1/s^2 + (L/s)*s^2*A*z/D^4) * y + (L/s*g)/D*w*t) := by
  field_simp

private theorem cancelMu (s D L P t : ℝ) (hs : s ≠ 0) :
    (s^3 + s^2*L)*D^4*(D^8*P) - (s^3*D^12)*t =
    s^3*D^12 * (P*(1+L/s)-t) := by
  field_simp

variable (C : ℝ) (F : ℂ → ℂ) {x : E}

theorem clearP_eq (hx : x ≠ 0) :
    clearP C x = (const x).D 0 ^ 8 * (const x).P C 0 :=
  cancelP C ((const x).s 0) ((const x).L 0) x.2.2 _ (Dpos hx).ne'

theorem clearG_eq (hx : x ≠ 0) :
    clearG C x = ((const x).D 0 : ℂ)^8 * (const x).g C 0 := by
  rw [clearG,clearP_eq _ hx,Path.g]
  push_cast
  ring

theorem clearV_eq (hx : x ≠ 0) :
    clearV C x = (const x).multiplier 0 • (const x).v C 0 := by
  have hs : (const x).s 0 ≠ 0 := (pos.mpr hx).ne'
  simp only [clearV,clearG_eq _ hx,Complex.real_smul,Path.multiplier,Path.v,Path.ω,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  exact cancelV _ _ _ _ (Complex.ofReal_ne_zero.mpr hs)

theorem clearM_eq (hx : x ≠ 0) :
    clearM C F x = (const x).multiplier 0 • (const x).M C F 0 := by
  have hs : (const x).s 0 ≠ 0 := (pos.mpr hx).ne'
  simp only [clearM,clearG_eq _ hx,Complex.real_smul,Path.multiplier,Path.M,Path.v,Path.ω,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  exact cancelM _ _ _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hs)
    (Complex.ofReal_ne_zero.mpr (Dpos hx).ne')

theorem clearMu_eq (hx : x ≠ 0) :
    clearMu C F x = (const x).multiplier 0 * (const x).μ C F 0 := by
  have hs : (const x).s 0 ≠ 0 := (pos.mpr hx).ne'
  simp only [clearMu,clearP_eq _ hx,clearM_eq _ _ hx,real_inner_smul_right,
    Path.multiplier,Path.μ,Path.ω]
  exact cancelMu _ _ _ _ _ hs

theorem field_eq_cleared : field C F = cleared C F := by
  funext x
  by_cases hx : x = 0
  · subst x
    simp [field,cleared,Path.multiplier,Path.s,Path.A,Path.L,const]
    rfl
  simp only [field,cleared,aux,Prod.smul_mk,clearV_eq _ hx,clearMu_eq _ _ hx,clearM_eq _ _ hx]
  congr 1
  · simp only [Complex.real_smul]
    ring
  apply Prod.ext
  · simp only [smul_add,mul_smul]
    rw [smul_comm ((const x).multiplier 0) ((const x).A 0)]
  · exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
/-- The cleared formula has the same real regularity as the forcing term.
This includes data on the two coordinate planes and at the origin. -/
theorem cleared_contDiff {F : ℂ → ℂ} {n : WithTop ENat} (hf : ContDiff ℝ n F) :
    ContDiff ℝ n (cleared C F) := by
  have hz : ContDiff ℝ n (fun x : E => x.1) := contDiff_fst
  have hy : ContDiff ℝ n (fun x : E => x.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ n (fun x : E => x.2.2) := contDiff_snd.comp contDiff_snd
  have hl : ContDiff ℝ n (fun x : E => (const x).L 0) := hz.norm_sq ℂ
  have ha : ContDiff ℝ n (fun x : E => (const x).A 0) := (hy.norm_sq ℂ).add (ht.pow 2)
  have hs : ContDiff ℝ n (fun x : E => (const x).s 0) := hl.add ha
  have hd : ContDiff ℝ n (fun x : E => (const x).D 0) := ha.add (hs.mul hl)
  have hp : ContDiff ℝ n (clearP C) :=
    (((hs.mul hl).pow 8).neg.sub ((hs.pow 2).mul (hd.pow 8))).add
      ((((contDiff_const.mul ((hs.mul hl).pow 4)).mul (ht.pow 2)).mul hs).mul (hd.pow 3))
  have hc : ContDiff ℝ n Complex.ofReal := Complex.ofRealCLM.contDiff
  have hk : ContDiff ℝ n (starRingEnd ℂ) := Complex.conjCLE.contDiff
  have hL := hc.comp hl
  have hA := hc.comp ha
  have hS := hc.comp hs
  have hD := hc.comp hd
  have hg : ContDiff ℝ n (clearG C) :=
    (hc.comp (contDiff_const.mul hp)).add (contDiff_const.mul (hD.pow 8))
  have hv : ContDiff ℝ n (clearV C) :=
    (((hS.pow 2).mul (hD.pow 4)).mul hL).mul hg
  have hζ : ContDiff ℝ n (fun x : E => (const x).ζ 0) := hz.pow 2
  have hw : ContDiff ℝ n (fun x : E => 1-I*F ((const x).ζ 0)) :=
    contDiff_const.sub (contDiff_const.mul (hf.comp hζ))
  have hm : ContDiff ℝ n (clearM C F) :=
    ((((hS.mul (hD.pow 4)).add ((((hS.pow 4).mul hL).mul hA).mul (hk.comp hζ))).mul hg).mul
      hy).add ((((((hS.pow 2).mul (hD.pow 3)).mul hL).mul hg).mul hw).mul (hc.comp ht))
  have hμ : ContDiff ℝ n (clearMu C F) :=
    ((((hs.pow 3).add ((hs.pow 2).mul hl)).mul (hd.pow 4)).mul hp).sub (hy.inner ℝ hm)
  exact ((hv.div_const 2).mul hz).prodMk
    (((hμ.smul hy).add (ha.smul hm)).prodMk (hμ.mul ht))

theorem field_smooth {F : ℂ → ℂ} (hf : Differentiable ℂ F) (n : WithTop ENat) :
    ContDiff ℝ n (field C F) := by
  rw [field_eq_cleared]
  exact cleared_contDiff C ((show ContDiff ℂ n F from hf.contDiff).restrict_scalars ℝ)

theorem field_contDiff {F : ℂ → ℂ} (hf : Differentiable ℂ F) :
    ContDiff ℝ 1 (field C F) :=
  field_smooth C hf 1

end Stability.Slit.Space
