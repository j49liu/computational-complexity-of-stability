import Stability.Section06.PeriodSegmentCertified
import Stability.Section06.PeriodSegmentInterior

/-! For each positive input, lift a single countdown with one fixed
pair of exterior words. All its visits have the correct readout. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


variable {d : Devices} {b j : ℕ} {f : Symbol d.m d.H ≃ Stack.Letter b}
  {l : List (WireEdge (graph d))} {R η A B D : ℝ} {N : Set U} {G : U → U}
  {n : Network N G R η (wireGraph (graph d) f)} {γ : ℝ → U} {x y : E}
  {q : (graph d).Q}

theorem certified_chain {L : List (Log d.m d.H)} {u v : Sheet d.m d.H} {g : Header}
    (hr : Countdown.Midpoint.Run d u L v) (hg : Countdown.Entry d u g) (hf : Numbered f) :
    Certified f g.1 (L.flatMap fun w => w ++ [Wire.pause none]) := by
  induction hr generalizing g with
  | nil => exact certified_quiet (by simp [Wire.Quiet])
  | cons h _ ih =>
    obtain ⟨k,hk⟩ := Countdown.Midpoint.forward h
    obtain rfl := hg.unique hk.source
    rw [List.flatMap_cons]
    exact ((certified hf hk.shown).append (certified_quiet (by simp [Wire.Quiet,Wire.pause]))).append
      (ih (g := Countdown.pred g) hk.target)

theorem long_chain (d : Devices) {f : Symbol d.m d.H ≃ Stack.Letter b} (hf : Numbered f)
    {r : ℕ} (hr : Rates.Universal.U j r) :
    ∃ l u v, l.countP WireEdge.success = r+1 ∧ Certified f j (l.map WireEdge.label) ∧
      Run (wireGraph (graph d) f) (graph d).start u l (graph d).start v := by
  obtain ⟨t,B,hB⟩ := consecutive d hr
  let g : Header := (j,r+1,t,r+1)
  let M := B+Unary.writeCode g+2
  let z : Outer d.m d.H := fun _ => .left
  obtain ⟨L,he,hL⟩ := hB M (by unfold M; omega) z z
  have hc := certified_chain hL (g := g) ⟨M,z,z,by unfold M; omega,rfl⟩ hf
  obtain ⟨a,rfl,ha⟩ := hL.path f
  rw [logs_labels ha] at hc
  rw [logs_length] at he
  exact ⟨a,_,_,he,hc,ha⟩

theorem Network.Trace.chain {u w : Bool → Word b} {h : Width b R η} {a : ℝ}
    (t : n.Trace h B γ D (graph d).start u l (graph d).start w)
    (hq : Station (graph d) false q) (hs : Certified f j (l.map WireEdge.label))
    (hd : n.Distinct) (hc : n.Clear q) (ht : a ∈ Icc 0 D) (hx : x ∈ square η)
    (he : γ a = (n.site q).embed x) : Signal R η ((n.site q).real x) j := by
  obtain ⟨p,c,v,hl,hv,ha,_⟩ := t.prefix hd hc ht hx he
  have hpt : x = (n.site q).point h v :=
    (hd _ q _ hx _ ((n.site q).recover v h).choose_spec.1 (he.symm.trans hv)).2
  rw [hpt,Site.real_point]
  rcases List.eq_nil_or_concat p with rfl | ⟨p',e,heq⟩
  · exact (hq.1 ha.empty.1.symm).elim
  rw [List.concat_eq_append] at heq
  subst p
  obtain ⟨_,_,_,he'⟩ := ha.cut
  have hd' := (hq.2 e).mp he'.single.2.1.symm
  rw [hl,List.append_assoc,List.singleton_append,List.map_append,List.map_cons] at hs
  apply ha.signal h
  rw [wire_actions,List.map_append,List.map_singleton]
  exact hs _ _ _ rfl hd' []


end Stability.Period.Routing.Chart.Segment
