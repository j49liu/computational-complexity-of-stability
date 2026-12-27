import Stability.Section07.HomEquator
import Stability.Section11.GaussianTransfer

/-! Specializing the two templates at the same rational argument
gives the neighboring exact degrees. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {L : U → ℝ}
open Scalar Numeric
variable {A : Family} {q : ℕ → QCode}

theorem codes (hf : VectorForm k A) (hq : Computable q) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.field 2 (g e) = A (val (q e)) := by
  obtain ⟨l,_,rfl⟩ := hf.supported (s := fun _ => True) trivial
  refine ⟨_,(Poly.encode_pr 2).to_comp.comp ((Template.specialize_pr l).to_comp.comp hq),?_⟩
  intro e
  rw [Poly.field,Poly.decode_encode,Template.evaluate]

theorem polynomial_pair (hf : VectorForm (k+1) A) (hq : Computable q)
    (hl : ∀ e, ∃ L, Law m e L (A (val (q e))) k) :
    AnnularReduction 2 (k+1) ∧ AnnularReduction 2 (k+1+1) := by
  have hg : VectorForm (k+1+1) (fun a x => last x • A a x) := by
    rw [show k+1+1 = 1+(k+1) by omega]
    exact hf.smul (Form.axis w)
  obtain ⟨i,hi,hf'⟩ := codes hf hq
  obtain ⟨j,hj,hg'⟩ := codes hg hq
  refine ⟨⟨i,hi,fun e => ?_⟩,⟨j,hj,fun e => ?_⟩⟩
  · obtain ⟨L,h⟩ := hl e
    obtain ⟨x,hx,_⟩ := h.nonzero
    refine ⟨Poly.homogeneous_domain (Nat.succ_pos _) (by rw [hf']; exact h.hom)
      ⟨x,by rw [hf']; exact hx⟩,?_⟩
    rw [hf']
    exact ⟨h.hom,equatorial h.equator,h.both.1,h.both.2.2.1⟩
  obtain ⟨L,h⟩ := hl e
  obtain ⟨x,_,hx⟩ := h.nonzero
  refine ⟨Poly.homogeneous_domain (Nat.succ_pos _) (by rw [hg']; exact h.weighted_hom)
    ⟨x,by rw [hg']; exact hx⟩,?_⟩
  rw [hg']
  exact ⟨h.weighted_hom,equatorial (fun x hx => by rw [hx,zero_smul]),h.both.2.1,h.both.2.2.2⟩

theorem form_smooth (hf : VectorForm k A) (q : QCode) : ContDiff ℝ 1 (A (val q)) := by
  obtain ⟨l,_,rfl⟩ := hf.supported (s := fun _ => True) trivial
  rw [← Template.evaluate]
  exact (Gaussian.smooth_list _).of_le (by simp)

end Stability.Homogeneous
