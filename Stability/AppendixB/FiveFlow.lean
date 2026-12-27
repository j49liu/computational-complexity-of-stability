import Stability.AppendixB.FiveProgramSeries
import Stability.AppendixB.FiveIntervalCore
import Stability.AppendixB.FiveIntervalSeries
import Plane.OscMaximal

/-! Dynamics of the two complex coordinates. -/
noncomputable section
namespace Stability.Five.Program
open Plane Complex Set Filter
open scoped ComplexConjugate

abbrev PhaseSpace := (ℂ × ℂ) × ℝ


def first (z : ℂ) (t : ℝ) : ℂ := exp (↑(‖z‖^2*t)*I)*z
def scale (w : ℂ) (t : ℝ) := Real.sqrt (1+2*‖w‖^2*t)
def second (w : ℂ) (t : ℝ) : ℂ := exp (↑t*I)*w / ↑(scale w t)
def pair (p : ℂ × ℂ) (t : ℝ) := (first p.1 t, second p.2 t)
def pairField (p : ℂ × ℂ) := (I*↑(‖p.1‖^2)*p.1, (I-↑(‖p.2‖^2))*p.2)

variable {k e : ℕ} {t : ℝ}

@[simp] theorem first_zero (z : ℂ) : first z 0 = z := by simp [first]
@[simp] theorem second_zero (w : ℂ) : second w 0 = w := by simp [second,scale]

@[simp] theorem first_norm (z : ℂ) (t : ℝ) : ‖first z t‖ = ‖z‖ := by
  rw [first,norm_mul,norm_exp_ofReal_mul_I,one_mul]

theorem scale_pos (w : ℂ) (ht : 0 ≤ t) : 0 < scale w t := by unfold scale; positivity

theorem scale_sq (w : ℂ) (ht : 0 ≤ t) : scale w t^2 = 1+2*‖w‖^2*t :=
  Real.sq_sqrt (by positivity)

theorem second_norm (w : ℂ) (ht : 0 ≤ t) : ‖second w t‖ = ‖w‖ / scale w t := by
  rw [second,norm_div,norm_mul,norm_exp_ofReal_mul_I,one_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos (scale_pos w ht)]

theorem second_sq (w : ℂ) (ht : 0 ≤ t) : ‖second w t‖^2 = g (‖w‖^2) t := by
  rw [second_norm w ht,div_pow,scale_sq w ht,g]

theorem second_le (w : ℂ) (ht : 0 ≤ t) : ‖second w t‖ ≤ ‖w‖ := by
  rw [second_norm w ht]
  refine div_le_self (norm_nonneg _) ?_
  have := scale_pos w ht
  nlinarith [scale_sq w ht,mul_nonneg (show 0 ≤ 2*‖w‖^2 by positivity) ht]


theorem first_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (first z) (I*↑(‖first z t‖^2)*first z t) t := by
  rw [first_norm]
  convert! ((((hasDerivAt_id' t).const_mul (‖z‖^2)).ofReal_comp.mul_const I).cexp).mul_const z
    using 1
  unfold first
  simp only [mul_one]
  ring

theorem scale_deriv (w : ℂ) (ht : 0 ≤ t) :
    HasDerivAt (scale w) (‖w‖^2 / scale w t) t := by
  have h := (((hasDerivAt_id' t).const_mul (2*‖w‖^2)).const_add 1).sqrt (by positivity)
  convert! h using 1
  unfold scale
  field_simp

theorem second_deriv (w : ℂ) (ht : 0 ≤ t) :
    HasDerivAt (second w) ((I-↑(‖second w t‖^2))*second w t) t := by
  have h := ((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp.mul_const w
  have hs := (scale_deriv w ht).ofReal_comp
  have hn : (scale w t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (scale_pos w ht).ne'
  rw [second_norm w ht]
  convert! h.div hs hn using 1
  unfold second
  push_cast
  field_simp

theorem pair_deriv (p : ℂ × ℂ) (ht : 0 ≤ t) :
    HasDerivAt (pair p) (pairField (pair p t)) t :=
  (first_deriv p.1 t).prodMk (second_deriv p.2 ht)

theorem pair_solves (p : ℂ × ℂ) : ODE.Solves pairField p (pair p) :=
  ⟨by simp [pair],fun _ ht => (pair_deriv p ht).hasDerivWithinAt⟩

theorem pair_lip : LocallyLipschitz pairField := by
  have h₁ : ContDiff ℝ 1 (fun p : ℂ × ℂ => (↑(‖p.1‖^2):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.norm_sq ℝ)
  have h₂ : ContDiff ℝ 1 (fun p : ℂ × ℂ => (↑(‖p.2‖^2):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.norm_sq ℝ)
  have h : ContDiff ℝ 1 pairField :=
    ((contDiff_const.mul h₁).mul contDiff_fst).prodMk ((contDiff_const.sub h₂).mul contDiff_snd)
  exact h.locallyLipschitz


variable {p : PhaseSpace} {γ : ℝ → PhaseSpace}

theorem pair_solution (h : ODE.Solves (field k e) p γ) :
    ODE.Solves pairField p.1 (fun s => (γ s).1) :=
  ⟨congrArg Prod.fst h.1,fun s hs =>
    (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ).hasFDerivAt.comp_hasDerivWithinAt s (h.2 _ hs)⟩

theorem pair_eq (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    (γ t).1 = pair p.1 t :=
  (pair_solution h).unique (pair_solves _) pair_lip ht

theorem radius (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    ‖(γ t).1.1‖ = ‖p.1.1‖ := by rw [pair_eq h ht]; exact first_norm _ _

theorem second_radius (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    ‖(γ t).1.2‖^2 = g (‖p.1.2‖^2) t := by rw [pair_eq h ht]; exact second_sq _ ht

theorem radius_le (h : ODE.Solves (field k e) p γ) (ht : 0 ≤ t) :
    ‖(γ t).1.2‖ ≤ ‖p.1.2‖ := by rw [pair_eq h ht]; exact second_le _ ht

theorem radius_anti (h : ODE.Solves (field k e) p γ) :
    AntitoneOn (fun s => ‖(γ s).1.2‖) (Ici 0) := by
  intro a ha b hb hab
  have h₁ := second_radius h ha
  have h₂ := second_radius h hb
  unfold g at h₁ h₂
  have hs : ‖(γ b).1.2‖^2 ≤ ‖(γ a).1.2‖^2 := by
    rw [h₁,h₂]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (by have : 0 ≤ a := ha; positivity) (by gcongr)
  exact le_of_sq_le_sq hs (norm_nonneg _)

theorem pair_arc (h : LocalFlow.Arc (field k e) p t γ) :
    LocalFlow.Arc pairField p.1 t (fun s => (γ s).1) :=
  ⟨congrArg Prod.fst h.start,fun s hs =>
    (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ).hasFDerivAt.comp_hasDerivAt s (h.solve _ hs)⟩

theorem pair_arc_eq (h : LocalFlow.Arc (field k e) p t γ) (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Icc 0 t) : (γ s).1 = pair p.1 s := by
  have h' := (pair_arc h).restrict (s := s) (by rwa [uIcc_of_le ht])
  exact (h'.value pair_lip).symm.trans
    (LocalFlow.agrees_on_lip pair_lip (pair_solves _) hs.1 ⟨_,h'⟩)

end Stability.Five.Program
