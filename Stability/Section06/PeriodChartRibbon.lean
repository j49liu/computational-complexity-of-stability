import Stability.Section06.PeriodChartGenerators

/-! # Transport along a family of short connectors

On each rectangle the initial boundary point moves along the assigned
edge, while the other boundary point follows the actual chart orbit.
A chain of such rectangles gives a direct test of the edge action.
The short connectors at consecutive seams are allowed to be deformed
or subdivided. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Pull Pull.Param Matrix
open scoped Matrix.Norms.Operator

theorem both_moving {U : ℝ → Mat} {P Q : ℝ → Law}
    (h : linked U (fun s => mat (P s)) (fun s => mat (Q s)))
    (hp : Law.Regular P) (hq : Law.Regular Q) :
    U 1 * transport P = transport Q * U 0 := by
  let A := fun t => mat (P t)
  let B := fundamental A
  have hb : Parallel A B := fundamental_solves (mat_continuous hp)
  have hl : linked B (fun _ => 0) A := by
    intro t ht
    simpa using! hb.2 t ht
  have hh := moving_product (hl.comp h) (fun _ _ => rfl) hq
  rw [hb.1,mul_one] at hh
  exact hh

variable {M : List (Param Sq)} {p q : Param ℝ} {x y z w : ℝ × ℝ}

theorem rectangle (h : Chain M p q)
    (h₀ : travel (M.map (fun F => F.slice 0)) x y)
    (h₁ : travel (M.map (fun F => F.slice 1)) z w) :
    Law.Carries (p.law 1) x z ↔ Law.Carries (q.law 1) y w := by
  have hL : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  have hR : (1:ℝ) ∈ Picard.I := right_mem_Icc.mpr zero_le_one
  have hp := regular h.boundaries.1
  have hq := regular h.boundaries.2
  have hm := both_moving h.deformation hp hq
  rw [travel_slice h.strips hL,piecewise (h.regular hL)] at h₀
  rw [travel_slice h.strips hR,piecewise (h.regular hR)] at h₁
  rw [carries hq,h₀,mulVec_mulVec,← hm,← mulVec_mulVec]
  constructor
  · intro hs
    rwa [← (carries hp _ _).mp hs]
  intro hh
  obtain ⟨v,hv,he⟩ := solution_column hp x
  rw [← he] at hh
  obtain ⟨B,hB,hf⟩ := piecewise_affine (M.map (fun F => F.slice 1)) (by
    intro t ht
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp ht
    exact (h.strips F hF).slice hR)
  have hf' (u : ℝ × ℝ) : column w = product (laws M 1) *ᵥ column u ↔ w = B.act u := by
    rw [← piecewise (h.regular hR),← travel_slice h.strips hR]
    exact hf _ _
  rw [hB.1 (((hf' z).mp h₁).symm.trans ((hf' v).mp hh))]
  exact hv

/-- Horizontal composition of rectangles of connectors. The two
outer lists P,Q are the fixed time slices. Each pair of moving paths
may itself have any finite subdivision on either boundary. -/
inductive Ribbon : List (Param ℝ) → List (Param ℝ) → List (Param ℝ) → List (Param ℝ) → Prop where
  | one {M : List (Param Sq)} {p q} : Chain M p q →
      Ribbon (M.map (fun F => F.slice 0)) (M.map (fun F => F.slice 1)) [p] [q]
  | append {P Q R A B C D} : Ribbon P Q A B → Ribbon Q R C D →
      Ribbon P R (A ++ C) (B ++ D)
  | deform {P Q A B P' Q' A' B'} : Ribbon P Q A B →
      Homotopic P P' → Homotopic Q Q' → Homotopic A A' → Homotopic B B' →
      Ribbon P' Q' A' B'

namespace Ribbon
variable {P Q A B : List (Param ℝ)}

theorem law (h : Ribbon P Q A B) :
    ∃ (f g : Arrow), Function.Bijective f.act ∧ Function.Bijective g.act ∧
      (∀ x y, travel P x y ↔ y = f.act x) ∧ (∀ x y, travel Q x y ↔ y = g.act x) ∧
      ∀ x y, travel A x y ↔ travel B (f.act x) (g.act y) := by
  induction h with
  | @one M p q h =>
    have hr (t : ℝ) (ht : t ∈ Picard.I) : ∀ f ∈ M.map (fun F => F.slice t), f.path := by
      intro f hf
      obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hf
      exact (h.strips F hF).slice ht
    obtain ⟨f,hf,h₀⟩ := piecewise_affine _ (hr 0 (left_mem_Icc.mpr zero_le_one))
    obtain ⟨g,hg,h₁⟩ := piecewise_affine _ (hr 1 (right_mem_Icc.mpr zero_le_one))
    refine ⟨f,g,hf,hg,h₀,h₁,fun x y => ?_⟩
    simpa only [travel,List.map_singleton,Law.Piecewise,exists_eq_right'] using!
      rectangle h (x:=x) (z:=y) ((h₀ _ _).mpr rfl) ((h₁ _ _).mpr rfl)
  | @append P Q R A B C D _ _ ih hi =>
    obtain ⟨f,g,hf,hg,h₀,h₁,he⟩ := ih
    obtain ⟨g',j,_,hj,h₂,h₃,he'⟩ := hi
    refine ⟨f,j,hf,hj,h₀,h₃,fun x y => ?_⟩
    have eq (u) : g'.act u = g.act u := (h₁ _ _).mp ((h₂ _ _).mpr rfl)
    rw [travel_append,travel_append]
    constructor
    · rintro ⟨u,hu,hv⟩
      exact ⟨_,(he _ _).mp hu,by rw [← eq]; exact (he' _ _).mp hv⟩
    rintro ⟨u,hu,hv⟩
    obtain ⟨v,rfl⟩ := hg.2 u
    exact ⟨_,(he _ _).mpr hu,(he' _ _).mpr (by rwa [eq])⟩
  | deform _ hp hq ha hb ih =>
    obtain ⟨f,g,hf,hg,h₀,h₁,he⟩ := ih
    exact ⟨f,g,hf,hg,fun x y => (hp.invariant x y).symm.trans (h₀ x y),
      fun x y => (hq.invariant x y).symm.trans (h₁ x y),
      fun x y => (ha.invariant x y).symm.trans ((he x y).trans (hb.invariant _ _))⟩

theorem transfer (h : Ribbon P Q A B) (h₀ : travel P x y) (h₁ : travel Q z w) :
    travel A x z ↔ travel B y w := by
  obtain ⟨_,_,_,_,ha,hb,he⟩ := h.law
  rw [(ha _ _).mp h₀,(hb _ _).mp h₁,he]

end Ribbon
end Stability.Period.Routing.Chart
