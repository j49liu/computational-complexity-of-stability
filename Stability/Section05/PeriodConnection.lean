import Stability.Section05.PeriodSurface
import Stability.Section05.PeriodGauge
import Stability.Section05.PeriodFlat

/-! # Flatness of the linear period connection as a one-form -/
noncomputable section
namespace Stability.Period.Surface
open Pole
open scoped Matrix.Norms.Operator

def ex : Z := (1,0)
def ey : Z := (0,1)

theorem decomposition (z : Z) : z = z.1 • ex + z.2 • ey := by
  ext <;> simp [ex,ey]

theorem eval (f : Lin M) (z : Z) : f z = z.1 • f ex + z.2 • f ey := by
  conv => lhs; rw [decomposition z]
  rw [map_add,map_smul,map_smul]

theorem of_basis {A : Form} (hs : ∀ z ≠ 0, ContDiffAt ℝ 1 A z)
    (h : ∀ z ≠ 0, fderiv ℝ A z ex ey - fderiv ℝ A z ey ex =
      A z ex * A z ey - A z ey * A z ex) : FlatForm A := by
  refine ⟨hs,?_⟩
  intro z hz u v
  let D := fderiv ℝ A z
  have hd (x y : Z) : D x y =
      x.1 • (y.1 • D ex ex + y.2 • D ex ey) + x.2 • (y.1 • D ey ex + y.2 • D ey ey) := by
    conv => lhs; rw [decomposition x]
    rw [map_add,map_smul,map_smul,add_apply,
      smul_apply,smul_apply,← eval,← eval]
  have hh : D ex ey = A z ex * A z ey - A z ey * A z ex + D ey ex :=
    sub_eq_iff_eq_add.mp (h z hz)
  change D u v - D v u = _
  rw [hd,hd v u,hh,eval (A z) u,eval (A z) v]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

def dx : M →L[ℝ] Lin M := ContinuousLinearMap.smulRightL ℝ Z M
  (ContinuousLinearMap.fst ℝ ℝ ℝ)

def dy : M →L[ℝ] Lin M := ContinuousLinearMap.smulRightL ℝ Z M
  (ContinuousLinearMap.snd ℝ ℝ ℝ)

def conn (z : Z) : Lin M := dx (horizontal z.2 z.1) + dy (vertical z.1 z.2)

theorem conn_apply (z v : Z) : conn z v =
    v.1 • horizontal z.2 z.1 + v.2 • vertical z.1 z.2 := rfl

theorem nonzero {z : Z} (hz : z ≠ 0) : z.2^2 + z.1^4 ≠ 0 := by
  intro h
  have hx : z.1 = 0 := by
    by_contra ha
    have hp : 0 < z.2^2 + z.1^4 := by positivity
    exact hp.ne' h
  rw [hx] at h
  apply hz
  ext
  · exact hx
  · change z.2 = 0
    nlinarith

theorem conn_smooth (z : Z) (hz : z ≠ 0) : ContDiffAt ℝ 1 conn z := by
  have hn : (z.2:ℂ)^2 + (z.1:ℂ)^4 ≠ 0 := by exact_mod_cast nonzero hz
  have hv : (fun z : Z => vertical z.1 z.2) = fun z =>
      ((z.2:ℂ)^2 + (z.1:ℂ)^4)⁻¹ • ((z.2:ℂ) • (!![-1/4,0;0,1/4] : M) +
        (z.1:ℂ) • (!![0,-1/2;0,0] : M) + (z.1:ℂ)^3 • (!![0,0;-1/8,0] : M)) := by
    funext x
    unfold vertical
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hx : ContDiffAt ℝ 1 (fun z : Z => (z.1:ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_fst
  have hy : ContDiffAt ℝ 1 (fun z : Z => (z.2:ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd
  have h₁ : ContDiffAt ℝ 1 (fun z : Z => horizontal z.2 z.1) z := by
    unfold horizontal
    fun_prop (disch := exact hn)
  have h₂ : ContDiffAt ℝ 1 (fun z : Z => vertical z.1 z.2) z := by
    rw [hv]
    fun_prop (disch := exact hn)
  exact (dx.contDiff.contDiffAt.comp z h₁).add (dy.contDiff.contDiffAt.comp z h₂)

theorem conn_x (x y : ℝ) : conn (x,y) ex =
    (Flat.Mu x y).map Complex.ofReal := by
  rw [conn_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex,Flat.Mu,horizontal] <;> ring

theorem conn_y (x y : ℝ) : conn (x,y) ey =
    (Flat.Mv x y).map Complex.ofReal := by
  rw [conn_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ey,Flat.Mv,vertical] <;> ring

theorem deriv_component {x : ℝ} {p : ℝ → Z} {v : Z}
    (hp : HasDerivAt p v x) (hn : p x ≠ 0)
    (d : Z) (i j : Fin 2) {f : ℝ → ℝ}
    (he : ∀ s, conn (p s) d i j = (f s : ℂ)) :
    fderiv ℝ conn (p x) v d i j = ((deriv f x : ℝ) : ℂ) := by
  have h := ((conn_smooth _ hn).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hp
  have hk := (ContinuousLinearMap.apply ℝ M d).hasFDerivAt.comp_hasDerivAt x h
  have hh : HasDerivAt (fun s => (f s:ℂ)) (fderiv ℝ conn (p x) v d i j) x := by
    rw [show (fun s => (f s:ℂ)) = fun s => conn (p s) d i j by funext s; rw [he]]
    exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hk
  have hf : DifferentiableAt ℝ f x := by
    simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hh).differentiableAt
  exact hh.unique hf.hasDerivAt.ofReal_comp

theorem connection : FlatForm conn := by
  apply of_basis conn_smooth
  rintro ⟨x,y⟩ hz
  have hx : HasDerivAt (fun t => (t,y)) ex x := (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  have hy : HasDerivAt (fun t => (x,t)) ey y := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' y)
  ext i j
  have hd := deriv_component hx hz ey i j (f := fun s => Flat.Mv s y i j)
    (fun s => by rw [conn_y]; rfl)
  have he := deriv_component hy hz ex i j (f := fun s => Flat.Mu x s i j)
    (fun s => by rw [conn_x]; rfl)
  rw [Matrix.sub_apply,hd,he,← Complex.ofReal_sub,Flat.linear (nonzero hz),conn_x,conn_y]
  simp [Matrix.mul_apply,Fin.sum_univ_two]

end Stability.Period.Surface
