import Stability.Section07.HomColumn

/-! A computable family of cleared columns suffices for the entire
degree and dimension range in the homogeneous LS statement. -/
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

namespace Data
variable (s : Data m q) {l : ℕ} (h : s.patch.Fits l)

private theorem inc (c : ℝ) (v : U) :
    Lift.inclusion (c • v) = c • Lift.inclusion v := by
  apply (sep 2).symm.injective
  rw [map_smul,Lift.inclusion,Lift.inclusion]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Pi.smul_apply,
    smul_eq_mul,mul_zero]

theorem law (e : ℕ) : Law m e (fun z => delay l z * s.V e z)
    (s.field h (val (q e))) (2*(l+1)) where
  toSpeed := s.scaled _ _
  smooth := form_smooth (s.form h) _
  hom := (s.form h).scale _
  equator _ := s.equator h _
  field x hx hw := by
    change vertical x ≠ 0 at hw
    rw [s.unit h _ hx,s.column h,s.scalar h,s.rate,s.motion,inc,
      delay_eq l hw,hx,div_one,push,smul_add,Columns.project_smul,Columns.project_smul,
      Columns.project_smul,smul_smul,smul_smul,smul_smul,pow_succ]
    congr 2 <;> ring

theorem pair (h : s.patch.Fits l) :
    AnnularReduction 2 (2*(l+1)+1) ∧ AnnularReduction 2 (2*(l+1)+1+1) :=
  polynomial_pair (s.form h) s.code fun e => ⟨_,s.law h e⟩

theorem all (s : Data m q) :
    ∃ d₀, ∀ n ≥ 2, ∀ D ≥ d₀, AnnularReduction n D := by
  obtain ⟨r,hr⟩ := Filter.eventually_atTop.mp s.patch.fits
  refine ⟨(2*(r+1)+1)+1,AnnularReduction.adjacent ?_⟩
  rintro D hD ⟨t,rfl⟩
  rw [show t = (t-1)+1 by omega]
  exact s.pair (hr _ (by omega))

end Data

end Stability.Homogeneous

