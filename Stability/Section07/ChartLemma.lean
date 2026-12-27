import Stability.Section07.ChartInspect

/-! # Lemma 6.2

One chart handles all executions. Its polynomial readout uses the
same gauge and the same field as both the decoding and replay proofs. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Period.Routing (read)
open Period.Routing.Chart (angular angular_zero)
variable {K : ℝ}

theorem lemma_6_2 (hK : 1 < K) :
    ∃ (s : WindowCode.System) (b : ℕ) (f : Symbol s.m s.H ≃ Stack.Letter b)
      (R : Choices K (b+1) (Padding.clock s.c)) (P : Chart) (a : Reading P R.C)
      (o : Sections P R.C a.seen s f R.η),
      Numbered f ∧ o.net.Every ∧ o.AllVisits ∧ o.net.Infinite (port_width R) ∧
      (∀ q ∈ closure P.N, P.success.Q q ≠ 0) ∧ Nonempty (Physical P R.C a.seen s) ∧
      (∀ q, P.hit q → 0 < read (angular P.H P.success.R P.success.W) q ∧
        0 < Period.Routing.Chart.vertical (P.G q)) ∧
      (∀ q, P.success.Q q = 0 → P.G q = 0 ∧
        read (angular P.H P.success.R P.success.W) q = 0) := by
  obtain ⟨s,hs⟩ := WindowCode.lemma_4_2
  obtain ⟨b,f,hf⟩ := hs.numbered
  obtain ⟨R⟩ := choices hK (b+1) _ hs.strict
  obtain ⟨a⟩ := interpreter_stations s
  obtain ⟨c,hc⟩ := WireEmbedding.ready (graph s) f (m := R.C.m) (port_width R)
    (by linarith [R.thin,R.C.small])
  let d := c.frame hc
  let W := c.windows hc a
  let v := WireEmbedding.Setup.placement a R.C c hc
  let : Finite (WireEdge (graph s)) := WireEdge.finite _ f
  have hg : Period.Routing.Chart.Tube.Smooth d.W d.p d.X d.Y :=
    ⟨fun x hx => d.paths.smooth x (d.covered hx),d.smoothX,d.smoothY⟩
  have hm := v.drawing.nominal c.prescribed hg (fun x hx => d.paths.curves x (d.covered hx))
    (fun x hx => d.paths.surface x (d.covered hx))
  obtain ⟨ε,he,hb⟩ := v.drawing.uniform (port_width R) hg hm d.plane
  obtain ⟨g,q,ht,hF,hX,hY,_,hr⟩ := gauge (d := d) (J := Fin 0) Fin.elim0 hc.2 he R.thin
  let pl := v.place (port_width R) ht (hb g hF hX hY)
  let o := pl.sections ht (port_width R) q
  obtain ⟨u,hu⟩ := hr W
  let P := W.chart g q
  have ev : ∃ w : Sections P R.C u.seen s f R.η, w.net.Every := by
    rw [hu]
    exact ⟨o,c.every g ht (hb g hF hX hY)⟩
  obtain ⟨w,hw⟩ := ev
  exact ⟨s,b,f,R,P,u,w,hf,hw,w.all_visits (port_width R) hf R.times hw,
    w.net.infinite _,c.clear_rim,w.physical (port_width R) hf R.times,
    P.success.global_up P.oriented,fun q => angular_zero _ _ _ q⟩

end Stability.Radial.Lift.Chart

