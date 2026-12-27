import Stability.Section07.ChartEvery
import Stability.Section07.ChartCircuit

/-! # Inspection at every visit during a complete epoch

A visit to a section must be a junction of the actual path. The
prefix up to that junction determines all unmatched writes there. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
variable {V J : Type} {b : ℕ} {R η A D d : ℝ} {N : Set U} {G : U → U}
  {g : Graph V J b} {γ : ℝ → U} {i k q : V} {x y z : E} {l : List J}
  {n : Network N G R η g}

theorem Network.Path.junction (hp : n.Path γ A i x l D k y)
    (h : Width b R η) (hd : n.Distinct) (hc : n.Clear q)
    (ht : d ∈ Icc A D) (hz : z ∈ square η) (he : γ d = (n.site q).embed z) :
    ∃ a c, l = a ++ c ∧ n.Path γ A i x a d q z := by
  induction hp with
  | @nil a i x hx ha =>
    obtain rfl := le_antisymm ht.1 ht.2
    obtain ⟨rfl,rfl⟩ := hd i q x hx z hz (ha.symm.trans he)
    exact ⟨[],[],rfl,.nil hx ha⟩
  | @cons a c u j k x y w l hb _ ih =>
    rcases le_or_gt c d with hcd | hcd
    · obtain ⟨m,r,rfl,hm⟩ := ih ⟨hcd,ht.2⟩
      exact ⟨j::m,r,rfl,.cons hb hm⟩
    rcases ht.1.eq_or_lt with rfl | had
    · obtain ⟨hx,_,ha,_⟩ := hb.endpoints h
      obtain ⟨rfl,rfl⟩ := hd _ q x hx z hz (ha.symm.trans he)
      exact ⟨[],_,rfl,.nil hx ha⟩
    obtain ⟨hle,v,h₀,h₁,_,hv⟩ := hb
    have inc : StrictMonoOn (fun t => (v t).1) (Icc a c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact (show ContinuousOn v (Icc a c) from
          fun t ht => (hv t ht).2.2.continuousAt.continuousWithinAt).fst
      · intro t ht
        obtain ⟨hm,_,hd⟩ := hv t (interior_subset ht)
        have hv' : HasDerivAt (fun r => (v r).1) ((n.tube j).field (v t)).1 t :=
          (hasFDerivAt_fst (𝕜 := ℝ) (p := v t)).comp_hasDerivAt t hd
        rw [hv'.deriv]
        exact (n.tube j).flow.positive.trans_le ((n.tube j).flow.speed _ hm)
    have hm : d ∈ Icc a c := ⟨had.le,hcd.le⟩
    have lo := inc (left_mem_Icc.mpr hle) hm had
    have hi := inc hm (right_mem_Icc.mpr hle) hcd
    obtain ⟨hv',eq,_⟩ := hv d hm
    exact (hc j (v d) ⟨⟨(congrArg Prod.fst h₀).symm.trans_lt lo,hi.trans_eq h₁⟩,hv'.2⟩
      z hz (he.symm.trans eq)).elim

open Panel

theorem Network.Path.every {m j : ℕ} {H : Type} {i : Bool} {p : Circuit m H} {q : p.Q}
    {f : Symbol m H ≃ Stack.Letter b} {l : List (WireEdge p)}
    {n : Network N G R η (wireGraph p f)} (hp : n.Path γ A p.start x l D p.start y)
    (h : Width b R η) (hq : Station p i q) (hs : Stamp f (l.map WireEdge.label) i j)
    (hd : n.Distinct) (hc : n.Clear q) (ht : d ∈ Icc A D) (hz : z ∈ square η)
    (he : γ d = (n.site q).embed z) : Signal R η ((n.site q).real z) j := by
  obtain ⟨a,c,hl,ha⟩ := hp.junction h hd hc ht hz he
  rcases List.eq_nil_or_concat a with rfl | ⟨a',e,heq⟩
  · exact (hq.1 (ha.run h).empty.1.symm).elim
  rw [List.concat_eq_append] at heq
  subst a
  exact ha.sentinels h (hq.reads (c := c) hs (by simpa using hl) (ha.last_dst h).symm)

end Stability.Period.Routing.Chart.Segment

namespace Stability.Radial.Lift.Chart.Sections
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Section (E)
variable {K η : ℝ} {F : Constants K} {P : Chart} {s : WindowCode.System}
  {b : ℕ} {f : Symbol s.m s.H ≃ Stack.Letter b} {a : Reading P F}
  (o : Sections P F a.seen s f η)

def AllVisits : Prop :=
  ∀ γ A D, P.Epoch γ A D →
    ∃ w, Wire.Epoch (graph s) (o.decode (γ A)) w (o.decode (γ D)) ∧
      ∀ j n, Reports s w j n → ∀ i q, Station (graph s) i q →
        ∀ d ∈ Icc A D, ∀ z ∈ square η, γ d = (o.net.site q).embed z →
          |Period.Routing.read P.D (γ d) / scale F (if i then j + F.T j n else j) - 1| < F.δ/40

theorem all_visits (h : Width b (Parameter.base ^ F.m) η)
    (hf : Numbered f) (ht : F.T = Padding.clock s.c) (ha : o.net.Every) : o.AllVisits := by
  intro γ A D he
  obtain ⟨x,hx,ha'⟩ := o.entry _ (he.path A (left_mem_Icc.mpr he.lt.le)).1 he.first
  obtain ⟨y,hy,hd⟩ := o.entry _ (he.path D (right_mem_Icc.mpr he.lt.le)).1 he.last
  obtain ⟨_,hp,_⟩ := ha he.lt.le (fun t ht => (he.path t ht).symm) hx hy ha' hd
  obtain ⟨l,rfl,_,hw⟩ := hp.first_return h he.lt
    (fun t ht z hz heq => he.inside _ ht (heq.symm ▸ o.hits z hz))
  rw [o.decoder hx ha',o.decoder hy hd]
  refine ⟨_,hw,?_⟩
  intro j n hr i q hq d hd z hz heq
  obtain ⟨h₀,h₁⟩ := marks hf ht hr
  rw [heq]
  apply a.measure
  apply o.measure i q hq _ hz
  apply hp.every h hq _ o.distinct (o.clear _) hd hz heq
  cases i
  · exact h₀
  · exact h₁

end Stability.Radial.Lift.Chart.Sections

