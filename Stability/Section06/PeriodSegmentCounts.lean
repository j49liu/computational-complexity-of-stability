import Stability.Section06.PeriodSegmentCounterChart

/-! Each accepted segment with two or more recorded hits gives
a positive input. Conversely every positive input realizes a whole
segment with at least the prescribed number of hits. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


namespace CounterChart
variable {d : Devices} {b : ℕ} {f : Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {e r : ℕ}

theorem Count.sound (hr : o.Count e r) (hr' : 0 < r) :
    ∃ k, Rates.Universal.U e k ∧ r ≤ k+1 := by
  obtain ⟨γ,A,D,time,ht,ha,hd,hm,hγ,hg⟩ := hr
  have hp : o.net.Ports γ A D := o.ports γ A D ((hm 0).1.1.trans (hm 0).1.2)
    (ha ▸ (hm 0).2) (hd ▸ (hm (Fin.last r)).2) hγ
  obtain ⟨l,x,y,hl,hle⟩ := Network.cuts o.width (fun t h => (hγ _ h).1) o.smooth
    o.distinct o.separated (o.clear _) hp time ht ha hd
    (fun i => o.entry _ (hγ _ (hm i).1).2 (hm i).2)
  obtain ⟨_,_,_,g,_,_,hb,hu,a,hₐ,z,hz,he,hs⟩ :=
    hl.countdown o.width o.numbered o.site (hr'.trans_le hle)
  have htest := hg a (Ioo_subset_Icc_self hₐ) z hz he
  rw [he] at htest
  have heq := Angle.static_test zero_lt_one o.large o.small (o.low e) (o.high e)
    (o.display z hz _ hs) htest.1 htest.2
  rw [heq] at hu
  exact ⟨_,hu,by omega⟩

theorem realizes (o : CounterChart d f N G R η) (hr : Rates.Universal.U e r) :
    o.Count e (r+1) := by
  obtain ⟨l,u,v,he,hc,hl⟩ := long_chain d o.numbered hr
  obtain ⟨_,_,_,_,hn,hh⟩ := o.net.lift o.width
  obtain ⟨D,γ,_,_,_,_,hγ,tr⟩ := hh hl
  have hret := tr.returns o.true_hit
  rw [he] at hret
  obtain ⟨time,ht,hm,ha,hd⟩ := hret
  refine ⟨γ,0,D,time,ht,ha,hd,hm,fun t h => ⟨(hγ t h).1,hn (hγ t h).2⟩,?_⟩
  intro t ht x hx h
  have hs := tr.chain o.site hc o.distinct (o.clear _) ht hx h
  rw [h]
  exact o.passes (o.display x hx _ hs)
end CounterChart


end Stability.Period.Routing.Chart.Segment

