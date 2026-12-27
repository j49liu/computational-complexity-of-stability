import Stability.Section07.ChartSectionsRead

/-! Replay a physical epoch on a single arc. All visits to either
inspection section have the reported value, and a common bound on
the duration per edge gives a linear bound in the physical trace. -/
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

include o h hf ht in
theorem physical : Nonempty (Physical P F seen s) := by
  obtain ⟨L,_,hL,_,_,hl⟩ := o.net.lift h
  let code := fun u => (o.net.site (graph s).start).place h (Transfer.tapeCode f u)
  refine ⟨⟨o.decode,code,L,hL,1,fun _ _ _ => o.read h hf ht,?_⟩⟩
  intro u w v j n he hr
  obtain ⟨l,_,rfl,hl'⟩ := (wire_epoch_iff _ _).mp he
  obtain ⟨D,γ,_,hd,ha,hb,hγ,t⟩ := hl hl'
  refine ⟨D,γ,ha,hb,?_,?_,fun r h => o.inside (t.inside r h),
    fun r h => (hγ r h).1.hasDerivWithinAt,?_⟩
  · rw [ha]
    exact o.hits _ ((o.net.site _).recover _ h).choose_spec.1
  · simpa only [List.length_append,List.length_singleton,List.length_map,Nat.cast_add,
      Nat.cast_one,pow_one,mul_comm L] using hd
  obtain ⟨h₀,h₁⟩ := marks hf ht hr
  obtain ⟨q,hq⟩ := station (inspection s false)
  obtain ⟨r,hr⟩ := station (inspection s true)
  obtain ⟨d,hd,x,hx,he,_⟩ := t.display hr h₁
  refine ⟨⟨d,hd,by rw [he]; exact o.visit _ _ hr _ hx⟩,?_,?_⟩
  · intro a ha hv
    obtain ⟨z,hz,eq⟩ := o.detect _ _ hq _ (t.inside a ha) hv
    rw [eq]
    exact o.measure _ _ hq _ hz _ (t.every hq h₀ o.distinct (o.clear q) ha hz eq)
  · intro a ha hv
    obtain ⟨z,hz,eq⟩ := o.detect _ _ hr _ (t.inside a ha) hv
    rw [eq]
    exact o.measure _ _ hr _ hz _ (t.every hr h₁ o.distinct (o.clear r) ha hz eq)

end Sections


end Stability.Radial.Lift.Chart

