import Stability.Section07.Ray

/-! Regularity of the switching factors. The first test depends only
on the chart point once the input is fixed. The second also depends
on the continuous squared radius. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)

theorem smooth {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V → ι → ℝ) (hv : ∀ i, ContDiff ℝ 1 (fun u => v u i)) (p : Separation.Poly ι) :
    ContDiff ℝ 1 (fun x => Separation.eval (v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [Separation.eval] using
      (contDiff_const (𝕜 := ℝ) (n := 1) (c := (c:ℝ)) (E := V))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    apply hp.mul
    simpa [Separation.eval] using hv i

theorem regular (a : ℝ) (p : Polynomial) : ContDiff ℝ 1 (fun u => readAt a u p) := by
  apply smooth (fun u i => Option.elim i a u)
  rintro (_|i) <;> simp <;> fun_prop

theorem vector_smooth (a : ℝ) : ContDiff ℝ 1 (I.vector a) :=
  contDiff_pi.mpr fun _ => regular _ _

def first (a : ℝ) (u : U) := test I.D I.Y I.S a u a
def second (a : ℝ) (u : U) (s : ℝ) := test I.D I.Y I.Ψ a u s
def den (J : ℕ) (a : ℝ) (u : U) (s : ℝ) :=
  Barrier.denominator J a s (readAt a u I.D) (readAt a u I.Y)

theorem switch (ha : 0 < a) : ContDiff ℝ 1 (I.first a) := by
  apply smooth (fun u => pair u (sensor I.D I.Y a u a)) _ I.S
  rintro (i|i)
  · simp [pair]; fun_prop
  have hd := regular a I.D
  have hy := regular a I.Y
  fin_cases i <;> simp [pair,sensor,Z] <;> fun_prop (disch := intros; positivity)

theorem denominator (J : ℕ) :
    ContinuousOn (fun t => I.den J a (O.v t) (O.s t)) (Ici 0) := by
  have hd := (regular a I.D).continuous.comp_continuousOn O.path
  have hy := (regular a I.Y).continuous.comp_continuousOn O.path
  have hs := O.input
  unfold den Barrier.denominator
  simpa only [Function.comp_def] using!
    (((continuousOn_const.add (hd.pow 2)).mul (continuousOn_const.add (hy.pow 2))).mul
      ((hs.pow 2).add (hd.pow 2))).mul ((hs.pow 2).add (hy.pow 2)) |>.pow J

theorem den_pos (J : ℕ) (ha : 0 < a) (u : U) {s : ℝ} (hs : 0 < s) :
    0 < I.den J a u s := by unfold den Barrier.denominator; positivity

theorem second_cont :
    ContinuousOn (fun t => I.second a (O.v t) (O.s t)) (Ici 0) := by
  let v (t : ℝ) := pair (O.v t) (sensor I.D I.Y a (O.v t) (O.s t))
  have hc : ContinuousOn v (Ici 0) := by
    apply continuousOn_pi.mpr
    rintro (i|i)
    · exact (continuous_apply i).comp_continuousOn O.path
    have hd := (regular a I.D).continuous.comp_continuousOn O.path
    have hy := (regular a I.Y).continuous.comp_continuousOn O.path
    have hs := O.input
    have hp (t : ℝ) (ht : t ∈ Ici 0) := (O.band t ht).1
    simp only [Function.comp_def] at hd hy
    fin_cases i <;> simp [v,pair,sensor,Z] <;>
      apply ContinuousOn.div <;> first | fun_prop | exact fun t ht => by have := hp t ht; positivity
  exact (smooth (fun u => u) (fun _ => by fun_prop) I.Ψ).continuous.comp_continuousOn hc

end Inspection
end Stability.Radial.Lift
