import Stability.Section06.PeriodChartVertex
import Stability.Section06.PeriodExecution

/-! # Transfer between recovered endpoint codes

A deformation of an edge path leaves a word of loops followed by
the arrival connector. Cancel the latter by injectivity. To decode
a stack move it suffices to check the six individual loop transports
against the motions in Section 5. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set
open Pull (Param)
open Pull.Param (travel Deform)

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K T L} {a : Actions} {P Q W : List (Param ℝ)}
    {x y : U} {u v : ℝ × ℝ}

theorem cancel_arrival (hq : ∀ f ∈ Q, f.path)
    (h : n.Reads a (W ++ Q) y u) (hv : n.Reads a Q y v) :
    travel W (a.code u.1 u.2) (a.code v.1 v.2) := by
  obtain ⟨w,hw,hq'⟩ := (Pull.Param.travel_append _ _ _ _).mp h
  obtain ⟨A,hA,ha⟩ := Pull.Param.piecewise_affine Q hq
  have he := hA.1 (((ha _ _).mp hq').symm.trans ((ha _ _).mp hv))
  rwa [← he]

theorem transfer {γ : ℝ → U} (hx : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (c : ℝ → ℝ) (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (hq : ∀ p ∈ Q, p.path)
    (hd : Deform (P ++ [n.trace γ]) (W ++ Q))
    (hu : n.Reads a P (γ 0) u) (hv : n.Reads a Q (γ 1) v) :
    travel W (a.code u.1 u.2) (a.code v.1 v.2) :=
  cancel_arrival hq ((hd.invariant _ _).mp
    ((Pull.Param.travel_append _ _ _ _).mpr ⟨_,hu,n.travel_trace hx c hγ⟩)) hv

/-- The connector family on the tube can itself be given as a chain
of smooth strips with varying endpoint, omitting a deformation of the
concatenated trajectory. -/
theorem transfer_moving {γ : ℝ → U} {M : List (Param Pull.Sq)} {p q : Param ℝ}
    (hx : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (c : ℝ → ℝ) (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (hs : ∀ t ∈ Law.segment, ContDiffAt ℝ 1 γ t)
    (h : Pull.Param.Chain M p q) (hp : Pull.Param.Still p) (he : Pull.Param.Same q (n.trace γ))
    (hq : ∀ f ∈ Q, f.path)
    (ha : Deform P (M.map (fun F => F.slice 0)))
    (hb : Deform (M.map (fun F => F.slice 1)) (W ++ Q))
    (hu : n.Reads a P (γ 0) u) (hv : n.Reads a Q (γ 1) v) :
    travel W (a.code u.1 u.2) (a.code v.1 v.2) := by
  have hh := n.moving_reads (a:=a) (u:=u) hx c hγ h hp he ((ha.invariant _ _).mp hu) hs
  exact cancel_arrival hq ((hb.invariant _ _).mp hh) hv

theorem transport_word {r q : ℝ} (π : Loop → List (Param ℝ))
    (h : ∀ i x y, travel (π i) x y → Branch.Motion r q i x y) (w : List Loop)
    (x y : ℝ × ℝ) (ht : travel (w.flatMap π) x y) : Branch.Moves r q w x y := by
  induction w generalizing x with
  | nil => exact Eq.symm ht
  | cons l w ih =>
    rw [List.flatMap_cons,Pull.Param.travel_append] at ht
    obtain ⟨z,h₀,h₁⟩ := ht
    exact ⟨z,h l x z h₀,ih z h₁⟩

open Stability.Stack

theorem decode_transport {r q : ℝ} (hr : Branch.Small 1 r) (hq : Branch.Small 4 q)
    (π : Loop → List (Param ℝ))
    (h : ∀ i x y, travel (π i) x y → Branch.Motion r q i x y) :
    ∃ a : Actions, a.P = Branch.center r q ∧ a.p = Oval.period ∧
      ∀ {b m : ℕ} {η : ℝ} {x y : Bool → ℝ} {e : Move b},
        η < 1/2 → (∀ i, |x i| ≤ η) → (∀ i, |y i| ≤ η) →
        travel ((loops m e).flatMap π) (response a x) (response a y) →
        Matches e (decode (rho^m) η b ∘ x) (decode (rho^m) η b ∘ y) := by
  obtain ⟨a,hP,hp,ha⟩ := Branch.word_transport hr hq
  refine ⟨a,hP,hp,?_⟩
  intro b m η x y e hη hx hy ht
  have he := (ha _ _ _).mp (transport_word π h _ _ _ ht)
  simpa only [recover] using run_matches a hη (by simpa only [recover] using hx)
    (by simpa only [recover] using hy) he

end Stability.Period.Routing.Chart
