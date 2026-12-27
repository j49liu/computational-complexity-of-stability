import Stability.Section09.Leading

/-! # The simultaneous polynomial family of Theorem 9.1 -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Plane Pad Power Scalar Numeric Stability.Endpoint.Code
namespace Lists
variable {n : ℕ}

open Moments.Polynomial (original rows euclid original_rows Leading)
open Angular Angular.Rotor
variable {N H m : ℕ} {u : Five N H ≃ Fin (n+2)} {p q l : TableField n}

open DegreePad

def Certified (n D i e : ℕ) :=
  let F := Poly.field n i
  Poly.Domain n D i ∧ HasFDerivAt (𝕜 := ℝ) F 0 0 ∧ Leading D (rows n i) ∧
    Uniform F ∧ Trivial F ∧ (∀ x, F x = 0 ↔ x = 0) ∧ ODE.LS F ∧
    (ODE.LAS F ↔ Index.Cofinite e) ∧ (ODE.GAS F ↔ Index.Total e)

theorem certify {A : Rotor N H} (hm : A.Degree m) (e : ℕ)
    (h : Rep u p (A.low m e (A.core.β e))) (k : Rep u l (A.mid m e (A.core.β e)))
    (a : Rep u q (highest m)) :
    Certified n (2*m+5) (index (combine (combine p l) q)) e := by
  have hj : Rep u (combine (combine p l) q) (A.physical m e (A.core.β e)) :=
    (h.add k).add a
  have hz := hj.vanishes (A.vanishes _ _ _)
  have hd := lower_degree h k
  have ht := hj.transfer
  obtain ⟨hu,hp,hs,hl,hg⟩ := hm.conclusions e
  have hr := ht.periodic hp
  exact ⟨a.domain hd hz,hj.jet (hm.jet _ _),a.leading hd,ht.bounded hu,hr,
    fun x => ⟨hr.only_zero x,fun he => by rw [he]; exact hz⟩,ht.ls.mpr hs,
    ht.las.trans hl,ht.gas.trans hg⟩

theorem print {A : Rotor N H} (hm : A.Degree m) (u : Five N H ≃ Fin (n+2)) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Certified n (2*m+5) (g e) e := by
  obtain ⟨p,hp,ep⟩ := emit A.core u hm.low
  obtain ⟨l,hl,el⟩ := emit A.core u hm.mid
  have hh : VForm (withInputs (fun _ _ => highest (N := N) (H := H) m)) :=
    (highest_form m).comp VForm.id.drop.drop
  obtain ⟨q,hq,eq⟩ := emit A.core u hh
  exact ⟨fun e => index (combine (combine (p e) (l e)) (q e)),
    (encoded_pr n).comp ((combine_pr _).comp ((combine_pr _).comp hp hl) hq),
    fun e => certify hm e (ep e) (el e) (eq e)⟩

end Lists

open Plane DegreePad
open Moments.Polynomial (rows Leading)

/-- Theorem 9.1. The field index n denotes physical dimension n+2.
Both answers of the reduction satisfy all displayed promises. -/
theorem polynomial_attraction :
    ∃ n D, 2 ≤ D ∧ ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Poly.Domain n D (g e) ∧ HasFDerivAt (𝕜 := ℝ) (Poly.field n (g e)) 0 0 ∧
      Leading D (rows n (g e)) ∧ Uniform (Poly.field n (g e)) ∧
      Trivial (Poly.field n (g e)) ∧ (∀ x, Poly.field n (g e) x = 0 ↔ x = 0) ∧
      ODE.LS (Poly.field n (g e)) ∧
      (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e) := by
  obtain ⟨N,H,⟨C⟩⟩ := setup_exists
  obtain ⟨A⟩ := Angular.rotor C
  obtain ⟨m,hm⟩ := A.degree
  obtain ⟨n,⟨u⟩⟩ := Lists.dimension N H
  exact ⟨n,2*m+5,by omega,Lists.print hm u⟩

theorem source : ∃ n D, 2 ≤ D ∧ Source n D := by
  obtain ⟨n,D,hD,g,hg,h⟩ := polynomial_attraction
  refine ⟨n,D,hD,g,hg.to_comp,fun e => ?_⟩
  obtain ⟨hv,hj,hl,_,ht,_,hs,ha⟩ := h e
  exact ⟨hv,hj,hl.inward hD,ht,hs,ha⟩

end Stability.Reward

