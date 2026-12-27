import Stability.Section06.PeriodChartSystem
import Stability.Section06.PeriodOvalChange

/-! # A common geometric and algebraic realization for all six loops

The doubled trigonometric loops have exactly the same periods as the
two half-oval integrations. We use their actual parametrizations to
supply the motion hypotheses, with the original normalization. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Pull (System Param)
open Pull.Param (travel Homotopic)
open Branch

variable {r q : ℝ}

theorem loop_paths (hr : Small 1 r) (hq : Small 4 q) :
    ∃ f : Loop → Param ℝ, (∀ i, (f i).Based r q) ∧
      ∀ i x y, Law.Carries ((f i).law 1) x y ↔ Motion r q i x y := by
  obtain ⟨l,j,hl,hj,el,ej⟩ := Pull.Oval.based hr hq
  have hc := Pull.Circle.based hr hq
  have he : Pull.Oval.period = Real.sqrt 2 * Oval.period := by
    rw [← OvalChange.normalized,← mul_assoc,Pull.Oval.scale,one_mul]
  let f : Loop → Param ℝ
    | .base => Pull.Circle.path r q
    | .back => (Pull.Circle.path r q).reverse
    | .first => l
    | .unfirst => l.reverse
    | .second => j
    | .unsecond => j.reverse
  refine ⟨f,?_,?_⟩
  · intro i
    cases i
    · exact hc
    · exact hc.reverse
    · exact hl
    · exact hl.reverse
    · exact hj
    · exact hj.reverse
  intro i x y
  cases i <;> simp only [f,Motion]
  · rw [Pull.Circle.law hr hq]
  · rw [Pull.Param.reverse_iff hc,Pull.Circle.law hr hq,Law.reverse_iff]
  · rw [el,OvalChange.normalized,oval_iff,one_mul]
  · rw [Pull.Param.reverse_iff hl,el,OvalChange.normalized,oval_iff,one_mul]
  · rw [ej,he,oval_iff]
  · rw [Pull.Param.reverse_iff hj,ej,he,oval_iff]

structure Generators (r q : ℝ) extends System r q where
  center_eq : actions.P = center r q
  period_eq : actions.p = Oval.period
  motion : ∀ i x y, Law.Carries ((paths i).law 1) x y ↔ Motion r q i x y

theorem generators (hr : Small 1 r) (hq : Small 4 q) : Nonempty (Generators r q) := by
  obtain ⟨f,hf,he⟩ := loop_paths hr hq
  obtain ⟨a,hP,hp,ha⟩ := word_transport hr hq
  refine ⟨⟨⟨a,f,hf,?_⟩,hP,hp,he⟩⟩
  intro i x y
  rw [he]
  simpa [Moves,Actions.run,eq_comm] using ha [i] x y

theorem quarter_generators : Nonempty (Generators (1/4) (1/4)) :=
  generators reference.1 reference.2.1

namespace Generators
variable (s : Generators r q)

theorem identification (i : Loop) (x y : ℝ × ℝ) :
    travel [s.paths i] x y ↔ Motion r q i x y :=
  (six s.toSystem i x y).trans ((s.realizes i x y).symm.trans (s.motion i x y))

theorem word (w : List Loop) (x y : ℝ × ℝ) :
    travel (w.map s.paths) x y ↔ Moves r q w x y := by
  induction w generalizing x with
  | nil => exact eq_comm
  | cons i w ih =>
    rw [List.map_cons,Pull.Param.travel_cons,Moves]
    exact exists_congr fun z => and_congr (s.motion _ _ _) (ih z)

theorem subdivided (w : List Loop) {W : List (Param ℝ)}
    (h : Homotopic (w.map s.paths) W) (x y : ℝ × ℝ) :
    travel W x y ↔ Moves r q w x y :=
  (h.invariant x y).symm.trans (s.word w x y)

end Generators
end Stability.Period.Routing.Chart
