import Stability.AppendixC.SlitCoordinates
import Stability.AppendixC.SlitComplex
import Stability.AppendixC.SlitVariables

/-! # Scalar Taylor names for the actual five real components

The first two slots store `z`, slot three stores `T`, and the final
two slots store `Y`. The only input-dependent term in the cleared
field is the scalar complex series evaluated at `z²`. -/

noncomputable section
namespace Stability.Slit.Space
open Plane Pad Power
open Complex (I)
open scoped ComplexConjugate

theorem chart_first (x : E) : (chart x).1 0 = x.1.re := rfl
theorem chart_second (x : E) : (chart x).1 1 = x.1.im := rfl
theorem chart_third (x : E) : (chart x).2 0 = x.2.2 := rfl
theorem chart_fourth (x : E) : (chart x).2 1 = x.2.1.re := rfl
theorem chart_last (x : E) : (chart x).2 2 = x.2.1.im := rfl

theorem unpack_chart (x : R5) :
    chart.symm x = (x.1 0 + I*x.1 1,x.2 1 + I*x.2 2,x.2 0) := by
  apply chart.injective
  rw [chart.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [chart_first,chart_second]
  · fin_cases i <;> simp [chart_third,chart_fourth,chart_last]


set_option maxHeartbeats 1000000 in
private theorem components (C : ℚ) {F : ℕ → ℂ → ℂ}
    (hz : TimesC (fun x : R5 => (chart.symm x).1))
    (hy : TimesC (fun x : R5 => (chart.symm x).2.1))
    (ht : Times (fun x : R5 => (chart.symm x).2.2))
    (hf : NamedC (fun e (x : R5) => F e ((const (chart.symm x)).ζ 0))) :
    NamedC (fun e x => (cleared C (F e) (chart.symm x)).1) ∧
    NamedC (fun e x => (cleared C (F e) (chart.symm x)).2.1) ∧
    Named (fun e x => (cleared C (F e) (chart.symm x)).2.2) := by
  let X (x : R5) := const (chart.symm x)
  have hl : Times (fun x => (X x).L 0) := hz.norm_sq
  have ha : Times (fun x => (X x).A 0) := Times.add hy.norm_sq (ht.pow 2)
  have hs : Times (fun x => (X x).s 0) := hl.add ha
  have hd : Times (fun x => (X x).D 0) := ha.add (hs.mul hl)
  have hp : Times (fun x => clearP C (chart.symm x)) :=
    Times.add (Times.sub (Times.neg (Times.pow (hs.mul hl) 8))
      (Times.mul (hs.pow 2) (hd.pow 8))) (Times.mul (Times.mul (Times.mul
        (Times.mul (Times.rat C) (Times.pow (hs.mul hl) 4)) (ht.pow 2)) hs) (hd.pow 3))
  have hL := TimesC.ofReal hl
  have hA := TimesC.ofReal ha
  have hS := TimesC.ofReal hs
  have hD := TimesC.ofReal hd
  have h₂ : Times (fun _ : R5 => (2:ℝ)) := by
    intro g hg
    simpa using Times.rat (n := 3) 2 hg
  have hg : TimesC (fun x => clearG C (chart.symm x)) :=
    (TimesC.ofReal (h₂.mul hp)).add (TimesC.imag.mul (hD.pow 8))
  have hv : TimesC (fun x => clearV C (chart.symm x)) :=
    (((hS.pow 2).mul (hD.pow 4)).mul hL).mul hg
  have hw : NamedC (fun e x => 1-I*F e ((X x).ζ 0)) :=
    TimesC.one.name.sub (TimesC.imag.times hf)
  have hζ : TimesC (fun x => (X x).ζ 0) := hz.pow 2
  have hm₀ : TimesC (fun x =>
      ((↑((X x).s 0):ℂ) * (↑((X x).D 0):ℂ)^4 +
        (↑((X x).s 0):ℂ)^4 * (X x).L 0 * (X x).A 0 * conj ((X x).ζ 0)) *
         clearG C (chart.symm x) * (chart.symm x).2.1) :=
    ((((hS.mul (hD.pow 4)).add ((((hS.pow 4).mul hL).mul hA).mul hζ.conjugate)).mul hg).mul hy)
  have hm : NamedC (fun e x => clearM C (F e) (chart.symm x)) :=
    hm₀.name.add ((TimesC.ofReal ht).times_right
      (((((hS.pow 2).mul (hD.pow 3)).mul hL).mul hg).times hw))
  have hμ : Named (fun e x => clearMu C (F e) (chart.symm x)) :=
    (Times.name (Times.mul (Times.mul (Times.add (hs.pow 3) (Times.mul (hs.pow 2) hl))
      (hd.pow 4)) hp)).sub (hy.inner hm)
  exact ⟨(hv.half.mul hz).name,
    (NamedC.smul_right hμ hy).add (NamedC.smul ha hm),ht.times_right hμ⟩



theorem realField_named (C : ℚ) {F : ℕ → ℂ → ℂ}
    (hf : NamedC (fun e (x : R5) => F e ((x.1 0 + I*x.1 1)^2))) :
    (∀ i, Named (fun e x => (realField C (F e) x).1 i)) ∧
    ∀ i, Named (fun e x => (realField C (F e) x).2 i) := by
  have hz : TimesC (fun x => (chart.symm x).1) := by
    simpa only [unpack_chart] using
      (TimesC.ofReal (Times.fst (n := 3) 0)).add
        (TimesC.imag.mul (TimesC.ofReal (Times.fst 1)))
  have hy : TimesC (fun x => (chart.symm x).2.1) := by
    simpa only [unpack_chart] using
      (TimesC.ofReal (Times.snd (n := 3) 1)).add
        (TimesC.imag.mul (TimesC.ofReal (Times.snd 2)))
  have ht : Times (fun x => (chart.symm x).2.2) := by
    intro g hg
    simpa only [unpack_chart] using (Times.snd (n := 3) 0) hg
  have hf' : NamedC (fun e x => F e ((const (chart.symm x)).ζ 0)) := by
    simp only [unpack_chart]
    exact hf
  obtain ⟨hv,hm,hT⟩ := components C hz hy ht hf'
  simp only [realField,field_eq_cleared]
  constructor
  · intro i
    fin_cases i
    · exact hv.1
    · exact hv.2
  intro i
  fin_cases i
  · exact hT
  · exact hm.1
  · exact hm.2

end Stability.Slit.Space

