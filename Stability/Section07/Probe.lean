import Stability.Section07.ChartDerivative
import Stability.Section07.Marker

/-! The marker field contains the factor |Q|⁴. Its logarithmic
derivative is a polynomial, and the polynomial identity still
holds on the zero locus of Q. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
structure Probe where
  F : Fin 3 → Polynomial
  R : Polynomial
  Y : Polynomial

namespace Probe
open Transport
variable (L : Probe)

def normSq := L.R^2 + L.Y^2
def G (i : Fin 3) := L.normSq^2 * L.F i
def g := L.normSq * (L.R * diff L.F L.Y - L.Y * diff L.F L.R)
def realPart := L.normSq * (L.R * diff L.F L.R + L.Y * diff L.F L.Y)

def complex (p q : Polynomial) (a : ℝ) (u : U) : ℂ :=
  ((readAt a u p:ℝ):ℂ) + (readAt a u q:ℂ) * Complex.I

def Q := complex L.R L.Y
def H := complex L.realPart L.g

@[simp] theorem re (p q : Polynomial) (a : ℝ) (u : U) :
    (complex p q a u).re = readAt a u p := by simp [complex]
@[simp] theorem im (p q : Polynomial) (a : ℝ) (u : U) :
    (complex p q a u).im = readAt a u q := by simp [complex]

theorem smooth (p q : Polynomial) (a : ℝ) : ContDiff ℝ 1 (complex p q a) :=
  (Complex.ofRealCLM.contDiff.comp (Inspection.regular a p)).add
    ((Complex.ofRealCLM.contDiff.comp (Inspection.regular a q)).mul contDiff_const)

theorem tangent (a : ℝ) (u : U) :
    fderiv ℝ (L.Q a) u (field L.F a u) =
      complex (diff L.F L.R) (diff L.F L.Y) a u := by
  have hd := ((chain L.F a L.R u).ofReal_comp).fun_add
    ((chain L.F a L.Y u).ofReal_comp.mul_const Complex.I)
  have hline : HasDerivAt (fun t : ℝ => u + t • field L.F a u) (field L.F a u) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (field L.F a u)).const_add u
  have hv := ((smooth L.R L.Y a).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) hline
  simpa [Q] using! hv.unique hd

set_option maxHeartbeats 600000 in
theorem chain_rule (a : ℝ) (u : U) :
    fderiv ℝ (L.Q a) u (field L.G a u) = L.H a u * L.Q a u := by
  have hf : field L.G a u = (readAt a u L.normSq)^2 • field L.F a u := by
    funext j
    simp [field,G]
  rw [hf,map_smul,L.tangent,Complex.real_smul]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,H,Q,re,im,
      normSq,g,realPart,map_mul,map_pow,map_add,map_sub] <;> ring

theorem zero (a : ℝ) (u : U) (hz : L.Q a u = 0) : readAt a u L.g = 0 := by
  have hr : readAt a u L.R = 0 := by simpa [Q] using congrArg Complex.re hz
  have hi : readAt a u L.Y = 0 := by simpa [Q] using congrArg Complex.im hz
  simp [g,hr,hi]

theorem up (a : ℝ) (u : U) (h : Ray (L.Q a u))
    (hy : 0 < readAt a u (diff L.F L.Y)) : 0 < readAt a u L.g := by
  have hr : 0 < readAt a u L.R := by simpa [Q] using h.1
  have hi : readAt a u L.Y = 0 := by simpa [Q] using h.2
  simp only [g,normSq,map_mul,map_add,map_pow,map_sub,hi,zero_mul,sub_zero]
  positivity

end Probe
end Stability.Radial.Lift
