import Stability.Section06.PeriodChartTransport

/-! # Conservation for a moving family of prefix paths

An endpoint may move. The transport matrices of a chain of strips
then solve the differential equation on the moving boundary, with
the initial transport matrix as initial condition. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Pull Pull.Param Matrix
open scoped Matrix.Norms.Operator

theorem moving_product {U L : ℝ → Mat} {T : ℝ → Law}
    (h : linked U L (fun t => mat (T t))) (hl : ∀ t ∈ Picard.I, L t = 0)
    (ht : Law.Regular T) : U 1 = transport T * U 0 := by
  let A := fun t => mat (T t)
  let B := fundamental A
  have ha : ContinuousOn A Picard.I := mat_continuous ht
  have hb : Parallel A B := fundamental_solves ha
  let V := fun t => U t + B t * (1 - U 0)
  have hv : Parallel A V := by
    refine ⟨by simp [V,hb.1],fun t h' => ?_⟩
    have hu : HasDerivAt U (A t * U t) t := by simpa only [hl _ h',mul_zero,sub_zero,A] using h t h'
    simpa only [V,mul_add,mul_assoc] using! (hu.fun_add ((hb.2 t h').mul_const (1 - U 0)))
  have he : U 1 + B 1 * (1 - U 0) = B 1 :=
    hv.unique hb ha (right_mem_Icc.mpr zero_le_one)
  change _ = B 1 * U 0
  rw [mul_sub,mul_one] at he
  have ha' : U 1 = B 1 - (B 1 - B 1 * U 0) := eq_sub_of_add_eq he
  rwa [sub_sub_cancel] at ha'

variable {P : List (Param Sq)} {p q : Param ℝ}

theorem moving_transport (h : Chain P p q) (hp : Still p) {x y z : ℝ × ℝ}
    (h₀ : travel (P.map (fun F => F.slice 0)) x y)
    (hb : Law.Carries (q.law 1) y z) :
    travel (P.map (fun F => F.slice 1)) x z := by
  have h₁ : (1:ℝ) ∈ Picard.I := right_mem_Icc.mpr zero_le_one
  have h₂ : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  have hq := regular h.boundaries.2
  have hm := moving_product h.deformation
    (fun _ ht => hp.zero h.boundaries.1 ht) hq
  rw [travel_slice h.strips h₂,piecewise (h.regular h₂)] at h₀
  rw [travel_slice h.strips h₁,piecewise (h.regular h₁),hm,← mulVec_mulVec,
    ← h₀,← carries hq]
  exact hb

namespace Realized
open Routing.Cross

variable {K : Set Cross.U} {T : Set (Cross.U × Form)} {d : Success} {L : Poly}
    (n : Realized d K T L) {γ : ℝ → Cross.U}

theorem moving_reads {a : Actions} {u : ℝ × ℝ}
    (hx : ∀ t ∈ Law.segment, γ t ∈ n.V) (c : ℝ → ℝ)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (h : Chain P p q) (hp : Still p) (hq : Same q (n.trace γ))
    (hu : n.Reads a (P.map (fun F => F.slice 0)) (γ 0) u)
    (hs : ∀ t ∈ Law.segment, ContDiffAt ℝ 1 γ t) :
    n.Reads a (P.map (fun F => F.slice 1)) (γ 1) u := by
  apply moving_transport h hp hu
  rw [congr_carries (hq.law h.boundaries.2 (n.trace_path hx hs))]
  obtain ⟨_,hh,hz⟩ := n.travel_trace hx c hγ
  change n.response (γ 1) = _ at hz
  rwa [hz]

theorem moving_conserved {a : Actions} {u v : ℝ × ℝ}
    (hx : ∀ t ∈ Law.segment, γ t ∈ n.V) (c : ℝ → ℝ)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (h : Chain P p q) (hp : Still p) (hq : Same q (n.trace γ))
    (hu : n.Reads a (P.map (fun F => F.slice 0)) (γ 0) u)
    (hv : n.Reads a (P.map (fun F => F.slice 1)) (γ 1) v)
    (hs : ∀ t ∈ Law.segment, ContDiffAt ℝ 1 γ t) : u = v := by
  have hh := n.moving_reads hx c hγ h hp hq hu hs
  obtain ⟨_,he⟩ := n.reads_iff (P:=P.map (fun F => F.slice 1)) (by
    intro f hf
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hf
    exact (h.strips F hF).slice (right_mem_Icc.mpr zero_le_one)) a (γ 1)
  exact ((he _).mp hh).trans ((he _).mp hv).symm

end Realized
end Stability.Period.Routing.Chart
