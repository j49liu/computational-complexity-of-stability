import Stability.Section09.SelectClock
import Stability.Section09.Square

/-! # Six real state coordinates for the three complex equations -/
noncomputable section
namespace Stability.Reward.Select
open Complex Filter Topology
open scoped ComplexConjugate
open HGAS.Analysis

def pair (x y : ℝ) : ℂ := x + y * I

def X (z : Vec (Fin 6)) := pair (z 0) (z 1)
def Y (z : Vec (Fin 6)) := pair (z 2) (z 3)
def U (z : Vec (Fin 6)) := pair (z 4) (z 5)
def triple (x y u : ℂ) : Vec (Fin 6) := ![x.re,x.im,y.re,y.im,u.re,u.im]

@[simp] theorem X_triple (x y u : ℂ) : X (triple x y u) = x := re_add_im _
@[simp] theorem Y_triple (x y u : ℂ) : Y (triple x y u) = y := re_add_im _
@[simp] theorem U_triple (x y u : ℂ) : U (triple x y u) = u := re_add_im _

theorem triple_size (x y u : ℂ) :
    size (triple x y u) = ‖x‖^2 + ‖y‖^2 + ‖u‖^2 := by
  simp [size_sum,Fin.sum_univ_six,triple,Complex.sq_norm,normSq_apply]
  ring

theorem re_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun s => (z s).re) a.re t := reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem im_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun s => (z s).im) a.im t := imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem pair_deriv {x y : ℝ → ℝ} {a : ℂ} {t : ℝ} (hx : HasDerivAt x a.re t)
    (hy : HasDerivAt y a.im t) : HasDerivAt (fun s => pair (x s) (y s)) a t := by
  exact (hx.ofReal_comp.add (hy.ofReal_comp.mul_const I)).congr_deriv (re_add_im a)

theorem triple_deriv {x y u : ℝ → ℂ} {a b c : ℂ} {t : ℝ} (hx : HasDerivAt x a t)
    (hy : HasDerivAt y b t) (hu : HasDerivAt u c t) :
    HasDerivAt (fun s => triple (x s) (y s) (u s)) (triple a b c) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact re_deriv hx
  · exact im_deriv hx
  · exact re_deriv hy
  · exact im_deriv hy
  · exact re_deriv hu
  · exact im_deriv hu

def field (p : ℝ) (z : Vec (Fin 6)) :=
  triple (rotating 1 (X z)) (rotating p (Y z)) (response (X z) (U z))

theorem to_motion {p : ℝ} {z : ℝ → Vec (Fin 6)}
    (h : ∀ t, HasDerivAt z (field p (z t)) t) :
    Motion p (X ∘ z) (Y ∘ z) (U ∘ z) :=
  ⟨fun t => pair_deriv (hasDerivAt_pi.mp (h t) 0) (hasDerivAt_pi.mp (h t) 1),
   fun t => pair_deriv (hasDerivAt_pi.mp (h t) 2) (hasDerivAt_pi.mp (h t) 3),
   fun t => pair_deriv (hasDerivAt_pi.mp (h t) 4) (hasDerivAt_pi.mp (h t) 5)⟩

end Stability.Reward.Select
