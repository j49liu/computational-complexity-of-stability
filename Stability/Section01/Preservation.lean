import Stability.Section01.Growth
import Stability.Section11.JetExtension
import Stability.Section07.OddFlow

/-!
# Preserving the additional promises in Sections 3, 4 and 11

The exponent is a positive odd integer. Using an exponent greater than
one preserves zero linearization. Every prescribed vanishing jet of order
strictly below the exponent passes to the enlarged space.
-/

noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power Euler Gaussian

variable {n m d k e : ℕ} {F : Space n → Space n} {K : ℝ}

theorem conjugacy (m : ℕ) (F : Space n → Space n) (x : Space (n+1)) :
    Padding.split n (lift m F x) = OddFlow.field m F (Padding.split n x) := by
  rw [lift,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem solves (hm : Odd m) {x : Space (n+1)}
    (h : ∃ γ, ODE.Solves F (Padding.split n x).1 γ) :
    ∃ η, ODE.Solves (lift m F) x η := by
  obtain ⟨γ,hγ⟩ := h
  exact ⟨_,pull_solution (conjugacy m F) (OddFlow.lift hm hγ (Padding.split n x).2)⟩

theorem restrict (hm : Odd m) (hm' : 1 < m) (hK : 1 ≤ K) (hf : Restricted K F) :
    Restricted K (lift m F) := by
  obtain ⟨he,hj,hh⟩ := hf
  refine ⟨equilibrium (by omega) he,Padding.extend_deriv hj hm',fun x => ?_⟩
  obtain ⟨hs,hb⟩ := hh (Padding.split n x).1
  refine ⟨solves hm hs,fun γ hγ t ht => ?_⟩
  obtain ⟨hu,hv⟩ := OddFlow.project hm (change_coordinates (conjugacy m F) hγ)
  exact growth hK (hb _ hu t ht) (hv t ht)

theorem bounded (hm : Odd m) (hf : BoundedImages F) :
    BoundedImages (lift m F) := by
  intro R
  obtain ⟨B,hB⟩ := hf R
  refine ⟨Real.sqrt (B^2+R^2),fun x hx => ?_⟩
  obtain ⟨hs,hb⟩ := hB _ ((smaller x).1.trans hx)
  refine ⟨solves hm hs,fun γ hγ t ht => ?_⟩
  obtain ⟨hu,hv⟩ := OddFlow.project hm (change_coordinates (conjugacy m F) hγ)
  exact uniform_bound hx (hb _ hu t ht) (hv t ht)

theorem tests (hm : Odd m) (n e : ℕ) :
    (ODE.LS (Poly.field (n+1) (index n m e)) ↔ ODE.LS (Poly.field n e)) ∧
    (ODE.LAS (Poly.field (n+1) (index n m e)) ↔ ODE.LAS (Poly.field n e)) ∧
    (ODE.GAS (Poly.field (n+1) (index n m e)) ↔ ODE.GAS (Poly.field n e)) := by
  rw [realizes]
  have h := conjugacy m (Poly.field n e)
  exact ⟨(Cube.conjugate_ls h).trans (OddFlow.ls hm _),
    (Cube.conjugate_las h).trans (OddFlow.las hm _),
    (Cube.conjugate_gas h).trans (OddFlow.gas hm _)⟩

def LocalInput (n d k e : ℕ) :=
  Poly.Domain n d e ∧ ZeroJet k (Poly.field n e) ∧ BoundedImages (Poly.field n e)

def AttractionInput (n d k : ℕ) (K : ℝ) (e : ℕ) :=
  Promised n d K e ∧ ZeroJet k (Poly.field n e)

theorem valid_ls (hm : Odd m) (hk : k < m) (hd : m < d) (h : LocalInput n d k e) :
    LocalInput (n+1) d k (index n m e) := by
  refine ⟨valid (by omega) hd h.1,?_⟩
  rw [realizes]
  exact ⟨Padding.extend_jet (smooth_list _) h.2.1 hk,bounded hm h.2.2⟩

theorem valid_attraction (hm : Odd m) (hm' : 1 < m) (hk : k < m) (hd : m < d)
    (hK : 1 ≤ K) (h : AttractionInput n d k K e) :
    AttractionInput (n+1) d k K (index n m e) := by
  refine ⟨⟨valid (by omega) hd h.1.1,?_⟩,?_⟩ <;> rw [realizes]
  · exact restrict hm hm' hK h.1.2
  · exact Padding.extend_jet (smooth_list _) h.2 hk

end Stability.PowerPadding
