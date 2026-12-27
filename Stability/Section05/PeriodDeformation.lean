import Stability.Section05.PeriodContinuous
import Stability.Section05.PeriodBoundary
import Stability.Section05.PeriodUniform

/-! # Homotopy invariance for continuous deformations

Approximate each internal seam once and use it on both sides. A
correction on each rectangle keeps the two prescribed paths exact.
The margin for the retraction is uniform by compactness. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Pull Pull.Param
namespace ContinuousStrip

variable {p q : ℝ → Z} {L K : List (Param ℝ)}

theorem Film.smooth (h : Film p q L K) :
    ∃ δ > 0, ∀ a b, Seam p δ a → Seam q δ b → Ribbon [project a] [project b] L K := by
  induction h with
  | @single G h =>
    obtain ⟨δ,hd,hm⟩ := h.margin
    obtain ⟨g,hg,he⟩ := square_approx h.cont hd
    refine ⟨δ,hd,fun a b ha hb => ?_⟩
    obtain ⟨H,hr,hf,hs⟩ := square_boundary hg he h.first h.last ha.smooth hb.smooth
      ⟨ha.zero,ha.one⟩ ⟨hb.zero,hb.one⟩ ha.near hb.near
    exact h.ribbon ha hb (H := H) (fun z hz => ⟨(hr z hz).1,hm z hz _ (hr z hz).2⟩) hf hs
  | @join x y z A B C D h _ i j =>
    obtain ⟨δ,hd,hi⟩ := i
    obtain ⟨ε,he,hj⟩ := j
    have hp := lt_min hd he
    obtain ⟨u,hu,h₀,h₁,hc⟩ := seam_approx h.boundary.2 hp
    have hm : Seam y (min δ ε) u := ⟨hu,h₀,h₁,hc⟩
    exact ⟨_,hp,fun a b ha hb =>
      (hi a u (ha.mono (min_le_left ..)) (hm.mono (min_le_left ..))).append
        (hj u b (hm.mono (min_le_right ..)) (hb.mono (min_le_right ..)))⟩

theorem Film.invariant (h : Film p q L K)
    (hp : ∀ t ∈ Picard.I, p t = p 0) (hq : ∀ t ∈ Picard.I, q t = q 0) (u v : ℝ × ℝ) :
    travel L u v ↔ travel K u v := by
  obtain ⟨δ,hd,hs⟩ := h.smooth
  have const {f : ℝ → Z} (hf : ∀ t ∈ Picard.I, f t = f 0) :
      Seam f δ (fun _ => f 0) :=
    ⟨contDiff_const,rfl,(hf _ one).symm,fun t ht => by simpa [hf t ht] using hd.le⟩
  exact (hs _ _ (const hp) (const hq)).transfer (stationary _ u) (stationary _ v)

/-- A common partition of the path parameter. The two boundary
paths are smooth piecewise, with arbitrary breakpoints. -/
inductive Pieces (F : Sq → Z) : ℝ → ℝ → List (Param ℝ) → List (Param ℝ) → Prop where
  | interval {x y : ℝ} : x ∈ Picard.I → y ∈ Picard.I → x ≤ y →
      (∀ t ∈ Picard.I, ContDiffAt ℝ 2 (fun t => F (0,Param.line x y t)) t) →
      (∀ t ∈ Picard.I, ContDiffAt ℝ 2 (fun t => F (1,Param.line x y t)) t) →
      Pieces F x y [coords (fun t => F (0,Param.line x y t))]
        [coords (fun t => F (1,Param.line x y t))]
  | join {x y z A B C D} : Pieces F x y A B → Pieces F y z C D →
      Pieces F x z (A ++ C) (B ++ D)

variable {F : Sq → Z} {x y : ℝ}

theorem Pieces.film (h : Pieces F x y L K)
    (hc : ContinuousOn F (Picard.I ×ˢ Picard.I))
    (hv : ∀ z ∈ Picard.I ×ˢ Picard.I, OnCurves (F z) ∧ F z ∈ Surface) :
    Film (edge F x) (edge F y) L K := by
  induction h with
  | @interval x y hx hy _ h₀ h₁ =>
    let G (z : Sq) := (z.1,Param.line x y z.2)
    have hm : MapsTo G (Picard.I ×ˢ Picard.I) (Picard.I ×ˢ Picard.I) :=
      fun _ hz => ⟨hz.1,line_mem hx hy hz.2⟩
    have hg : Rectangle (F ∘ G) :=
      ⟨hc.comp (by unfold G Param.line; fun_prop) hm,fun z hz => hv _ (hm hz),h₀,h₁⟩
    have he : edge (F ∘ G) 0 = edge F x := by funext s; simp [edge,G,Param.line]
    have he' : edge (F ∘ G) 1 = edge F y := by funext s; simp [edge,G,Param.line]
    rw [← he,← he']
    exact .single hg
  | join _ _ hi hj => exact hi.join hj

/-- Lemma 5.1. The interior of the square has no differentiability
hypothesis. Either list may undergo further subdivisions. -/
theorem lemma_5_1 (h : Pieces F 0 1 L K)
    (hc : ContinuousOn F (Picard.I ×ˢ Picard.I))
    (hv : ∀ z ∈ Picard.I ×ˢ Picard.I, OnCurves (F z) ∧ F z ∈ Surface)
    (hp : ∀ s ∈ Picard.I, F (s,0) = F (0,0)) (hq : ∀ s ∈ Picard.I, F (s,1) = F (0,1)) :
    ∃ U : Arrow, U.a * U.d - U.b * U.c = 1 ∧ Function.Bijective U.act ∧
      ∀ J, Homotopic L J ∨ Homotopic K J → ∀ u v, travel J u v ↔ v = U.act u := by
  have g := h.film hc hv
  obtain ⟨U,hU,ht⟩ := piecewise_affine L g.paths.1
  refine ⟨U,U.det,hU,?_⟩
  rintro J (hJ|hJ) u v
  · exact (hJ.invariant u v).symm.trans (ht u v)
  · exact (hJ.invariant u v).symm.trans ((g.invariant hp hq u v).symm.trans (ht u v))

end ContinuousStrip
end Stability.Period.Routing.Chart
