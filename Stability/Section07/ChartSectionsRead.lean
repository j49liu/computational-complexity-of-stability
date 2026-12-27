import Stability.Section07.ChartSections

/-! A trajectory between consecutive returns determines one
physical epoch. The two reported lengths are read at interior times. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Section (E)


variable {K : ℝ} {F : Constants K} {P : Chart} {s : WindowCode.System}
  {b : ℕ} {η : ℝ} {f : Symbol s.m s.H ≃ Stack.Letter b} {seen : U → ℕ → Prop}

namespace Sections
variable (o : Sections P F seen s f η)
  (h : Width b (Parameter.base ^ F.m) η)
  (hf : Numbered f) (ht : F.T = Padding.clock s.c)

theorem marks {l : List (WireEdge (graph s))} {j n : ℕ}
    (hf : Numbered f) (ht : F.T = Padding.clock s.c)
    (hr : Reports s (l.map WireEdge.label) j n) :
    let w := (l ++ [WireEdge.final (graph s)]).map WireEdge.label
    Stamp f w false j ∧ Stamp f w true (j+F.T j n) := by
  obtain ⟨a,z,he,ha,hz⟩ := hr
  simp only [List.map_append,List.map_singleton,he,ht]
  exact both hf ha hz

include o h hf ht in
theorem read {γ : ℝ → U} {A D : ℝ} (he : P.Epoch γ A D) :
    ∃ w, Wire.Epoch (graph s) (o.decode (γ A)) w (o.decode (γ D)) ∧
      ∀ j n, Reports s w j n →
        (∃ z ∈ Icc A D, γ z ∈ P.A ∧ seen (γ z) j) ∧
        ∃ z ∈ Ioo A D, γ z ∈ P.B ∧ seen (γ z) (j + F.T j n) := by
  obtain ⟨x,hx,ha⟩ := o.entry _ (he.path A (left_mem_Icc.mpr he.lt.le)).1 he.first
  obtain ⟨y,hy,hd⟩ := o.entry _ (he.path D (right_mem_Icc.mpr he.lt.le)).1 he.last
  have hg : ContDiff ℝ 1 P.G := contDiff_pi.mpr fun j =>
    contDiff_iff_contDiffAt.mpr (Period.Routing.read_smooth _)
  obtain ⟨_,hp,_⟩ := Period.Routing.Chart.Segment.Network.decode h o.distinct o.separated hg.locallyLipschitz
    (fun t ht => (he.path t ht).2) (o.ports _ _ _ he) (o.clear _) he.lt.le hx hy ha hd
  obtain ⟨l,rfl,_,hw⟩ := hp.first_return h he.lt
    (fun t ht z hz heq => he.inside _ ht (heq.symm ▸ o.hits z hz))
  rw [o.decoder hx ha,o.decoder hy hd]
  refine ⟨_,hw,?_⟩
  intro j n hr
  obtain ⟨h₀,h₁⟩ := marks hf ht hr
  obtain ⟨q,hq⟩ := station (inspection s false)
  obtain ⟨r,hr⟩ := station (inspection s true)
  obtain ⟨a,ha,x,hx,ea,hs⟩ := hp.display h hq h₀
  obtain ⟨d,hd,y,hy,ed,ht⟩ := hp.display h hr h₁
  refine ⟨⟨a,Ioo_subset_Icc_self ha,?_⟩,⟨d,hd,?_⟩⟩
  · rw [ea]
    exact ⟨o.visit _ _ hq _ hx,o.measure _ _ hq _ hx _ hs⟩
  · rw [ed]
    exact ⟨o.visit _ _ hr _ hy,o.measure _ _ hr _ hy _ ht⟩
end Sections


end Stability.Radial.Lift.Chart
