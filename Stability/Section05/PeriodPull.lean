import Stability.Section05.PeriodCurvature
import Stability.Section05.PeriodAffine
import Stability.Section05.PeriodHomotopy

/-! # Pullback of the affine connection and its curvature

A parametrization has six real coordinate functions. The constraint
equations need only hold on the parameter domain itself. This allows
closed intervals and rectangles, including their boundary points. -/
noncomputable section
namespace Stability.Period.Pull
open Matrix Extension Set
open scoped Matrix.Norms.Operator

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def mat (L : Law) : Mat := !![L.a,L.b,L.p; L.c,-L.a,L.q; 0,0,0]

theorem bracket {T S dS dT : Law} (hf : Law.Flat T S dS dT) :
    mat dS - mat dT = mat T * mat S - mat S * mat T := by
  obtain ⟨ha,hb,hc,hp,hq⟩ := hf
  unfold Law.lin₁ at hp
  unfold Law.lin₂ at hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> linarith

structure Param (E : Type) where
  u : E → ℝ
  V : E → ℝ
  r : E → ℝ
  y : E → ℝ
  R : E → ℝ
  Y : E → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Smooth (L : E → Law) (z : E) : Prop where
  a : ContDiffAt ℝ 1 (fun x => (L x).a) z
  b : ContDiffAt ℝ 1 (fun x => (L x).b) z
  c : ContDiffAt ℝ 1 (fun x => (L x).c) z
  p : ContDiffAt ℝ 1 (fun x => (L x).p) z
  q : ContDiffAt ℝ 1 (fun x => (L x).q) z

def dLaw (v : E) (L : E → Law) (z : E) : Law :=
  ⟨D v (fun x => (L x).a) z,D v (fun x => (L x).b) z,D v (fun x => (L x).c) z,
   D v (fun x => (L x).p) z,D v (fun x => (L x).q) z⟩

variable {L : E → Law} {z : E}

theorem Smooth.mat (h : Smooth L z) : ContDiffAt ℝ 1 (fun x => mat (L x)) z := by
  let f := (Matrix.ofLinearEquiv (m := Fin 3) (n := Fin 3) (α := ℝ) ℝ).toContinuousLinearEquiv
  refine (f.contDiff (n := 1)).contDiffAt.comp z (f := fun x i j => Pull.mat (L x) i j) ?_
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [Pull.mat,Matrix.of_apply] <;>
    first | exact h.a | exact h.b | exact h.c | exact h.a.neg | exact h.p | exact h.q |
      exact contDiffAt_const

theorem Smooth.deriv (h : Smooth L z) (v : E) :
    fderiv ℝ (fun x => Pull.mat (L x)) z v = Pull.mat (dLaw v L z) := by
  have he (i j : Fin 3) : fderiv ℝ (fun x => Pull.mat (L x)) z v i j =
      D v (fun x => Pull.mat (L x) i j) z := by
    let g := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    change _ = fderiv ℝ (g ∘ (fun x => Pull.mat (L x))) z v
    rw [(g.hasFDerivAt.comp z (h.mat.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl
  have hn : D v (fun x => -(L x).a) z = -D v (fun x => (L x).a) z := by
    change fderiv ℝ (-(fun x => (L x).a)) z v = _
    rw [(h.a.differentiableAt one_ne_zero).hasFDerivAt.neg.fderiv]
    rfl
  ext i j
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [Pull.mat,dLaw,D_const,hn]

namespace Param

variable (F : Param E)

structure Valid (n : WithTop ℕ∞) (z : E) : Prop where
  u : ContDiffAt ℝ n F.u z
  V : ContDiffAt ℝ n F.V z
  r : ContDiffAt ℝ n F.r z
  y : ContDiffAt ℝ n F.y z
  R : ContDiffAt ℝ n F.R z
  Y : ContDiffAt ℝ n F.Y z
  pos : 0 < F.V z ^ 2 + F.u z ^ 4
  one : curve (F.u z) (F.V z) (F.y z) (k 1 F.r z)
  four : curve (F.u z) (F.V z) (F.Y z) (k 4 F.R z)

def law (v z : E) : Law :=
  ⟨a F.u F.V v z,b F.u F.V v z,m F.u F.V v z,
   P 1 F.u F.V F.r F.y v z + P 4 F.u F.V F.R F.Y v z,
   Q 1 F.u F.V F.r F.y v z + Q 4 F.u F.V F.R F.Y v z⟩

def form (v z : E) := mat (F.law v z)

variable {F} {W : Set E} (hw : UniqueDiffOn ℝ W)
  (hf : ∀ z ∈ W, F.Valid 2 z) (hz : z ∈ W)
include hw hf hz

theorem sheets :
    Sheet 1 F.u F.V F.r F.y z ∧ Sheet 4 F.u F.V F.R F.Y z := by
  have p := hf z hz
  have h : Base F.u F.V z := ⟨p.u,p.V,p.pos⟩
  exact ⟨⟨h,p.r,p.y,W,hz,hw _ hz,fun x hx => (hf x hx).one⟩,
    ⟨h,p.R,p.Y,W,hz,hw _ hz,fun x hx => (hf x hx).four⟩⟩

theorem smooth (v : E) : Smooth (F.law v) z := by
  obtain ⟨p,q⟩ := sheets hw hf hz
  obtain ⟨hh,hb⟩ := p.toBase.smooth v
  obtain ⟨hp,hq⟩ := p.smooth v
  obtain ⟨hp',hq'⟩ := q.smooth v
  have hu := p.u₂.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  exact ⟨(contDiffAt_const.mul hh).div_const _,hb,((hu.pow 2).mul hb).div_const _,
    hp.add hp',hq.add hq'⟩

theorem flat (v w : E) :
    Law.Flat (F.law v z) (F.law w z) (dLaw v (F.law w) z) (dLaw w (F.law v) z) := by
  obtain ⟨p,q⟩ := sheets hw hf hz
  obtain ⟨ha,hb,hc⟩ := p.toBase.linear v w
  have hp (v) := (p.smooth v).1.differentiableAt one_ne_zero
  have hp' (v) := (q.smooth v).1.differentiableAt one_ne_zero
  have hq (v) := (p.smooth v).2.differentiableAt one_ne_zero
  have hq' (v) := (q.smooth v).2.differentiableAt one_ne_zero
  refine ⟨ha,hb,hc,?_,?_⟩ <;> simp only [law,dLaw,Law.lin₁,Law.lin₂]
  · rw [D_add v (hp w) (hp' w),D_add w (hp v) (hp' v)]
    linear_combination p.first v w + q.first v w
  rw [D_add v (hq w) (hq' w),D_add w (hq v) (hq' v)]
  linear_combination p.second v w + q.second v w

/-- The curvature identity on the parameter domain, including all cuts. -/
theorem curvature (v w : E) :
    fderiv ℝ (F.form w) z v - fderiv ℝ (F.form v) z w =
      F.form v z * F.form w z - F.form w z * F.form v z := by
  unfold form
  rw [(smooth hw hf hz w).deriv,(smooth hw hf hz v).deriv]
  exact bracket (flat hw hf hz v w)

end Param
end Stability.Period.Pull
