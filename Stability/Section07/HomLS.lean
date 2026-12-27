import Stability.Section07.HomAnnulus
import Stability.Section07.HomNorthern

/-! The homogeneous LS equivalence from the angular equations and
the identity on the northern section. The same witnesses work after
multiplication by the last coordinate. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {v B : ℝ → ℝ}
open Plane Stability.Uniform Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {x y : ℝ → E} {w : E →L[ℝ] ℝ} {k : ℕ} {K : ℝ}
variable {ι : U → E} {L : U → ℝ}

namespace Angular
variable (h : Angular m e F k K) (p : Northern m e F w K ι L)
include h p

theorem escape (he : ¬Set.Finite {j | Rates.Universal.U e j}) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x γ t, ‖x‖ < δ ∧ 0 < w x ∧ ODE.Solves F x γ ∧ 0 < t ∧ K ≤ ‖γ t‖ := by
  let r := min δ K
  have hr := lt_min hδ h.positive
  obtain ⟨u,hu,hu'⟩ : ∃ u, m.Witness e u ∧ -log r < u := by
    by_contra! hc
    exact he (m.finite_of_witness_bound hc)
  obtain ⟨x,hx,hpos,t,ht,z,hz,hk⟩ := p.lift h.hom hu
  have hxr : ‖x‖ < r := hx.trans_lt (by
    calc
      _ < exp (log r) := exp_lt_exp.mpr (by linarith)
      _ = r := exp_log hr)
  obtain ⟨y,hy,_⟩ := h.annuli x
  have ya : LocalFlow.Arc F x t y := ⟨hy.1,fun s _ => hy.2 s⟩
  have heq := (ya.value h.lip).symm.trans (hz.value h.lip)
  refine ⟨x,y,t,hxr.trans_le (min_le_left ..),hpos,hy.solves,?_,heq.symm ▸ hk⟩
  refine ht.lt_of_ne fun hzero => ?_
  rw [← hzero,hz.start] at hk
  exact hk.not_gt (hxr.trans_le (min_le_right ..))

theorem ls : ODE.LS F ↔ Set.Finite {j | Rates.Universal.U e j} := by
  constructor
  · intro hs
    by_contra he
    obtain ⟨δ,hδ,hb⟩ := hs K h.positive
    obtain ⟨x,γ,t,hx,_,hγ,ht,hk⟩ := h.escape p he δ hδ
    exact hk.not_gt ((hb x hx).2 γ hγ t ht.le)
  intro he
  obtain ⟨_,hb⟩ := h.amplification he
  exact hb.ls h.lip

theorem weighted_ls (hz : ∀ x, w x = 0 → F x = 0) :
    ODE.LS (fun x => w x • F x) ↔ Set.Finite {j | Rates.Universal.U e j} := by
  constructor
  · intro hs
    by_contra he
    exact h.annuli.weighted_not_ls h.lip hz h.positive (h.escape p he) hs
  intro he
  obtain ⟨_,hb⟩ := h.amplification he
  exact hb.weighted_ls h.lip hz

theorem both (hz : ∀ x, w x = 0 → F x = 0) :
    CompleteAnnuli F ∧ CompleteAnnuli (fun x => w x • F x) ∧
    (ODE.LS F ↔ Set.Finite {j | Rates.Universal.U e j}) ∧
    (ODE.LS (fun x => w x • F x) ↔ Set.Finite {j | Rates.Universal.U e j}) :=
  ⟨h.annuli,h.annuli.weighted h.lip hz,h.ls p,h.weighted_ls p hz⟩

end Angular

end Stability.Homogeneous

