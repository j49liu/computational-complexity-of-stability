import Stability.Section08.Cleared
import Stability.Section08.Compile
import Stability.Section08.Growth
import Stability.Section08.Unit
import Stability.Section08.Pad
import Stability.Section08.Reverse
import Stability.Section04.AttractionConstruction

/-! # The odd-degree branch of Theorem 8.2 above a fixed threshold

The arity and a homogeneous degree threshold are fixed before the
index is chosen. No degree-lowering theorem enters this construction. -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

variable {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

open Plane

theorem ls_iff_growth {d : ℕ} {f : Direction k → Direction k}
    (hf : LocallyLipschitz f) (hh : Homogeneous d f) (hd : 1 ≤ d)
    (he : ∀ x, mass x = 1 → f x = cleared D P j x) :
    ODE.LS f ↔ BoundedGrowth D P j := by
  have hex (x : Direction k) (hx : mass x = 1) :
      ∃ q, Angular mass (tangent D P) q ∧ q 0 = x := by
    obtain ⟨q,hq,hx'⟩ := path_exists D P hx
    exact ⟨q,⟨hq.unit,hq.flow⟩,hx'⟩
  have hc (q : ℝ → Direction k) (hq : Angular mass (tangent D P) q) :
      Continuous (fun t => rate D j (q t)) := (Path.mk hq.1 hq.2).rate_cont j
  rw [radial_iff hf hh hd speed_cont (fun _ h => speed_bounds h) he
    (unit_bounds k) scale hex hc]
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨L,fun q hq => hL q ⟨hq.unit,hq.flow⟩⟩
  rintro ⟨L,hL⟩
  exact ⟨L,fun q hq => hL q ⟨hq.1,hq.2⟩⟩

theorem Family.reduction (h : Family D F Q) (hj : Positive.Entries j F) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, Odd d → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Poly.Domain (3*k+3) d (g e) ∧ Homogeneous d (Poly.field (3*k+3) (g e)) ∧
        ODE.LS (-(Poly.field (3*k+3) (g e))) ∧
        (ODE.LS (Poly.field (3*k+3) (g e)) ↔ Index.FiniteSection e) := by
  have hn (e : ℕ) : ∃ x, (∑ i, frame k x i ^ 2) = 1 ∧ cleared D (F e) j x ≠ 0 := by
    simpa only [frame_mass] using sample D (F e) j
  obtain ⟨d₀,hd₀⟩ := compile_reverse (frame k) (fun e => cleared D (F e) j)
    (Form.components h j) (fun e => odd D (F e) j) hn
  refine ⟨d₀+1, Nat.succ_pos _,fun d hd ho => ?_⟩
  obtain ⟨g,hg,hg'⟩ := hd₀ d (by omega) ho
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨hv,hh,f,hf,hh',he,hs,hr⟩ := hg' e
  have hD : 1 ≤ D := (Nat.succ_le_succ (Nat.zero_le _)).trans h.fixed
  have hsph (x : Direction k) (hx : mass x = 1) := he x (by rw [frame_mass,hx])
  exact ⟨hv,hh,hr.mpr (reverse_ls hf hh' (by omega) hsph),
    hs.trans ((ls_iff_growth hf hh' (by omega) hsph).trans
      (growth_iff hD (fun i => (h.degree i).le) hj e))⟩

end Direction

open Plane

theorem odd_family :
    ∃ n d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, Odd d → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Poly.Domain n d (g e) ∧ Homogeneous d (Poly.field n (g e)) ∧
        ODE.LS (-(Poly.field n (g e))) ∧ (ODE.LS (Poly.field n (g e)) ↔ Index.FiniteSection e) := by
  obtain ⟨k,D,j,F,Q,_,hd,he,_,hj⟩ := Positive.polynomial
  have h : Direction.Family (max D Q.totalDegree+1) F Q :=
    ⟨Nat.lt_succ_of_le (le_max_right _ _),
      fun e => Nat.lt_succ_of_le ((hd e).trans (le_max_left _ _)),he⟩
  exact ⟨3*k+3,h.reduction hj⟩

theorem homogeneous_odd_ls :
    ∃ n₀ d₀ : ℕ, ∀ n ≥ n₀, ∀ d ≥ d₀, Odd d →
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨n₀,d₀,hpos,h⟩ := odd_family
  refine ⟨n₀,d₀,fun n hn d hd ho => ?_⟩
  obtain ⟨g,hg,hg'⟩ := h d hd ho
  obtain ⟨u,hu,hu'⟩ := pad hn (hpos.trans hd)
  refine ⟨Poly.homogeneous_upper n d,
    hard_of_complete_index Index.finite_complete (hu.to_comp.comp hg.to_comp) (fun e => ?_)⟩
  obtain ⟨hv,hh,_,hs⟩ := hg' e
  obtain ⟨hv',hh',hs'⟩ := hu' (g e) hv hh
  exact ⟨⟨hv',hh'⟩,hs'.trans hs⟩

end Stability.Uniform
