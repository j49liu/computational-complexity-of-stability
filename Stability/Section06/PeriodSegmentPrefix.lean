import Stability.Section06.PeriodSegmentMotionPath

/-! At a fixed longitudinal coordinate, one affine transport acts on
the entire transverse section. Its final piece can be a proper initial
segment of the current loop. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Set Filter Topology Pull
open Stability.Period.Section (E)

variable {x y : ℝ} {q : Param ℝ} {t : ℝ}

theorem arrow_carries (hq : q.path) (ht : t ∈ Picard.I) (v : ℝ × ℝ) :
    Law.Carries ((q.comp (Param.line 0 t)).law 1) v ((arrow hq t).act v) := by
  obtain ⟨u,h₀,hs,hu⟩ := solves hq v
  have hz : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  simpa [Param.line,h₀,hu t ht] using Param.reparam hq hs
    (fun r _ => (Param.line_smooth 0 t r).differentiableAt (by norm_num))
    (Param.line_mem hz ht)

theorem word_prefix (s : System x y) (w : List Loop) (t : ℝ) :
    ∃ L : List (ℝ → Law), (∀ T ∈ L, Law.Regular T) ∧
      ∀ u : E, Law.Piecewise L (Segment.respond s.actions u) ((word s w t).2 u) := by
  have hpath (l : List Loop) : ∀ p ∈ l.map s.paths, p.path := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact (s.based i).path
  have hdone (l : List Loop) (u : E) :
      Param.travel (l.map s.paths) (Segment.respond s.actions u) (after s l u) :=
    (s.run l _ _).mpr (after_apply s l u)
  suffices ∃ P : List (Param ℝ), (∀ p ∈ P, p.path) ∧
      ∀ u : E, Param.travel P (Segment.respond s.actions u) ((word s w t).2 u) by
    obtain ⟨P,hP,h⟩ := this
    refine ⟨P.map (fun p : Param ℝ => p.law 1),?_,h⟩
    intro T hT
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hT
    exact Param.regular (hP p hp)
  rcases word_local s w t with ⟨l,h⟩ | ⟨l,i,_,_,h⟩
  · rw [h.self_of_nhds]
    exact ⟨l.map s.paths,hpath l,hdone l⟩
  rw [h.self_of_nhds]
  let p := (s.paths i).comp (Param.line 0 (clock w l t))
  have hp : p.path := Param.subpath (s.based i).path (left_mem_Icc.mpr zero_le_one)
    (clock_mem w l t)
  refine ⟨l.map s.paths ++ [p],?_,fun u => ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpath l a ha
    exact (List.mem_singleton.mp ha).symm ▸ hp
  exact (Param.travel_append _ _ _ _).mpr
    ⟨_,hdone l u,_,arrow_carries (s.based i).path (clock_mem w l t) _,rfl⟩

end Stability.Period.Routing.Chart.Tube.Motion
