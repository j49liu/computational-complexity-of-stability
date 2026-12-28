import Stability.AppendixD.Clock.Arcs

/-! # Decomposition of the turn integral into the two harmonic sums -/

noncomputable section
namespace Stability.Isolation.Clock
open Set Real MeasureTheory Offsets
variable {m : ℕ} [NeZero m]

def positiveArc (t : Endpoint m → ℝ) (F : ℝ → ℂ) (i : Fin m) :=
  if i = 0 then (∫ x in (0:ℝ)..t (i,false), F x) + ∫ x in t (i-1,true)..2*π, F x
  else ∫ x in t (i-1,true)..t (i,false), F x

def negativeArc (t : Endpoint m → ℝ) (F : ℝ → ℂ) (i : Fin m) :=
  ∫ x in t (i,false)..t (i,true), F x

theorem turn_split (t : Endpoint m → ℝ) {F : ℝ → ℂ}
    (hi : ∀ a b, IntervalIntegrable F volume a b) :
    (∫ x in (0:ℝ)..2*π, F x) = ∑ i, (negativeArc t F i + positiveArc t F i) := by
  let G (y : ℝ) := ∫ x in (0:ℝ)..y, F x
  have hg (a b : ℝ) : (∫ x in a..b, F x) = G b - G a :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _))
  have hp (i : Fin m) : negativeArc t F i + positiveArc t F i =
      (G (t (i,true)) - G (t (i-1,true))) + (if i = 0 then G (2*π) else 0) := by
    unfold positiveArc negativeArc
    split
    · rw [hg,hg 0,hg _ (2*π),show G 0 = 0 by simp [G]]
      ring
    rw [hg,hg]
    ring
  have he := (Equiv.subRight (1 : Fin m)).sum_comp (fun j => G (t (j,true)))
  change (∑ i, G (t (i-1,true))) = ∑ i, G (t (i,true)) at he
  simp_rw [hp]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,he,sub_self,zero_add]
  simp [G]

private theorem arc_constant {ι : Type} [Fintype ι] (S : Schedule ι) (W : ℝ → ℝ)
    (k p : ℝ) {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, S.offset x = p) :
    (∫ x in a..b, sample W S.ideal k x) =
      character k p * ∫ x in a..b, sample W S.phase k x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hab]
  intro x hx
  simp only [sample,Schedule.ideal,h x hx,osc_add,character]
  ring

variable {A D : Fin m → ℝ} {t b : Endpoint m → ℝ} {g : ℝ}
  {ht : ∀ j, t j ∈ Ioo 0 (2*π)} {hop : ∀ j, b j * jump A D j < 0}
  {W : ℝ → ℝ} {k : ℝ}

theorem arc_positive (h : Interlaces t) (i : Fin m) :
    positiveArc t (sample W (schedule A D t b g ht hop).ideal k) i =
      character k (A (i-1)) * positiveArc t (sample W (schedule A D t b g ht hop).phase k) i := by
  by_cases hi : i = 0
  · subst i
    rw [positiveArc,positiveArc,ite_eq_left rfl,ite_eq_left rfl,mul_add]
    exact congrArg₂ (· + ·)
      (arc_constant _ W _ _ (ht (0,false)).1.le (fun _ hx => h.first hx.2))
      (arc_constant _ W _ _ (ht (0-1,true)).2.le (fun _ hx => h.last hx.1))
  rw [positiveArc,positiveArc,ite_eq_right hi,ite_eq_right hi]
  exact arc_constant _ W _ _ (h.next _ _ (prev_lt hi)).le (fun _ hx => h.positive _ hx)

theorem arc_negative (h : Interlaces t) (i : Fin m) :
    negativeArc t (sample W (schedule A D t b g ht hop).ideal k) i =
      character k (D i) * negativeArc t (sample W (schedule A D t b g ht hop).phase k) i :=
  arc_constant _ W _ _ (h.pair i).le (fun _ hx => h.negative _ hx)

theorem common_arc_moment {C P : ℂ} (h : Interlaces t) (hw : Continuous W)
    (hc : ∀ i, positiveArc t (sample W (schedule A D t b g ht hop).phase k) i = C)
    (hp : ∀ i, negativeArc t (sample W (schedule A D t b g ht hop).phase k) i = P) :
    moment W (schedule A D t b g ht hop).ideal k =
      C * harmonics k (List.ofFn A) + P * harmonics k (List.ofFn D) := by
  let S := schedule A D t b g ht hop
  have hi (a b) := sample_integrable (hw.intervalIntegrable a b) S.measurable_ideal k
  rw [moment,turn_split t hi]
  unfold S
  simp_rw [arc_positive h,arc_negative h,hc,hp]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  have he := (Equiv.subRight (1 : Fin m)).sum_comp (fun i => character k (A i))
  change (∑ i, character k (A (i-1))) = ∑ i, character k (A i) at he
  rw [he]
  simp only [harmonics,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  ring

end Stability.Isolation.Clock
