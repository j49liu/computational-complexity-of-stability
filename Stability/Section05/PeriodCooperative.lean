import Stability.Section05.PeriodGauge
import Stability.Section05.PeriodAffine

/-! # Real cooperative systems in the complex matrix formalism -/
noncomputable section
namespace Stability.Period.Pole
open Set
open scoped Matrix.Norms.Operator

def Good (A : M) := ∀ i j, 0 ≤ (A i j).re ∧ (A i j).im = 0

theorem Good.mul {A B : M} (ha : Good A) (hb : Good B) : Good (A * B) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Complex.add_re,Complex.mul_re,
    Complex.add_im,Complex.mul_im,(ha i 0).2,(ha i 1).2,(hb 0 j).2,(hb 1 j).2,
    zero_mul,mul_zero,add_zero,sub_zero,and_true]
  exact add_nonneg (mul_nonneg (ha i 0).1 (hb 0 j).1) (mul_nonneg (ha i 1).1 (hb 1 j).1)

def complexLaw (T : ℝ → Law) (t : ℝ) : M :=
  !![(T t).a,(T t).b;(T t).c,-((T t).a:ℂ)]

theorem mon_good {T : ℝ → Law} (hc : Law.Regular T)
    (hp : ∀ t ∈ Picard.I, 0 ≤ (T t).b ∧ 0 ≤ (T t).c) : Good (mon (complexLaw T)) := by
  have h : ContinuousOn (complexLaw T) Picard.I := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    have ha := Complex.continuous_ofReal.comp hc.a.domRestrict
    have hb := Complex.continuous_ofReal.comp hc.b.domRestrict
    have hcc := Complex.continuous_ofReal.comp hc.c.domRestrict
    fin_cases i <;> fin_cases j <;> simp [complexLaw] <;> first | exact ha | exact hb | exact hcc | exact ha.neg
  let U := fundamental (complexLaw T)
  have hu : Parallel (complexLaw T) U := fundamental_solves h
  intro i j
  have hd (k : Fin 2) (t) (ht : t ∈ Picard.I) :
      HasDerivAt (fun s => U s k j) ((complexLaw T t * U t) k j) t :=
    ((Matrix.entryLinearMap ℝ ℂ k j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (hu.2 t ht)
  have hr : Law.LinearSolution T (fun t => (U t 0 j).re) (fun t => (U t 1 j).re) := by
    intro t ht
    constructor
    · convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd 0 t ht) using 1
      simp [complexLaw,Matrix.mul_apply,Fin.sum_univ_two,Law.lin₁]
    · convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd 1 t ht) using 1
      simp [complexLaw,Matrix.mul_apply,Fin.sum_univ_two,Law.lin₂]
      ring
  have hi : Law.LinearSolution T (fun t => (U t 0 j).im) (fun t => (U t 1 j).im) := by
    intro t ht
    constructor
    · convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd 0 t ht) using 1
      simp [complexLaw,Matrix.mul_apply,Fin.sum_univ_two,Law.lin₁]
    · convert! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd 1 t ht) using 1
      simp [complexLaw,Matrix.mul_apply,Fin.sum_univ_two,Law.lin₂]
      ring
  have h₁ := hr.nonnegative hc.bound hp (by simp [hu.1,Matrix.one_apply]; split <;> simp)
    (by simp [hu.1,Matrix.one_apply]; split <;> simp) 1 (right_mem_Icc.mpr zero_le_one)
  have h₂ := hi.zero_end hc.bound (by simp [hu.1,Matrix.one_apply]; split <;> simp)
    (by simp [hu.1,Matrix.one_apply]; split <;> simp)
  fin_cases i
  · exact ⟨h₁.1,h₂.1⟩
  · exact ⟨h₁.2,h₂.2⟩

end Stability.Period.Pole
