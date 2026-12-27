import Stability.Section02.LocalTaylor
import Stability.Section11.GaussianCorollary
import Stability.Section11.AverageAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Polynomial germs and vanishing jets

On local names the polynomial exclusion must be an exclusion on the
germ. A nonpolynomial extension of a polynomial germ would have the
same local Taylor name. Analytic continuation rules out this ambiguity
for the entire names produced by Gaussian damping. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Filter Topology
variable {n e k : ℕ} {F G : Space n → Space n}

/-- Each coordinate agrees with a real polynomial in a neighborhood of zero. -/
def PolynomialGerm (F : Space n → Space n) :=
  ∀ i : Axis n, ∃ P : MvPolynomial (Axis n) ℝ,
    (fun x => component i (F x)) =ᶠ[𝓝 0] fun x =>
      MvPolynomial.aeval (fun j => component j x) P

theorem Accepts.germ (h : Accepts e F) (h' : Accepts e G) : F =ᶠ[𝓝 0] G := by
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (rat_pos e.unpair.1)] with x hx
  exact h.agree h' x (mem_ball_zero_iff.mp hx)

theorem polynomial_germ_congr (h : F =ᶠ[𝓝 0] G) :
    PolynomialGerm F ↔ PolynomialGerm G := by
  have hs (i : Axis n) : (fun x => component i (F x)) =ᶠ[𝓝 0] fun x => component i (G x) :=
    h.mono fun _ hx => congrArg (component i) hx
  constructor
  · intro hf i
    obtain ⟨P,hP⟩ := hf i
    exact ⟨P,(hs i).symm.trans hP⟩
  intro hg i
  obtain ⟨P,hP⟩ := hg i
  exact ⟨P,(hs i).trans hP⟩

theorem zero_jet_congr (h : F =ᶠ[𝓝 0] G) :
    Gaussian.ZeroJet k F ↔ Gaussian.ZeroJet k G := by
  have hj (j : ℕ) := (h.iteratedFDeriv ℝ j).eq_of_nhds
  simp only [Gaussian.ZeroJet,hj]

private theorem component_analytic (i : Axis n) (x : Space n) :
    AnalyticAt ℝ (component i) x := by
  cases i with
  | inl i =>
    exact ((ContinuousLinearMap.proj i : Euler.Net.Pt →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  | inr i =>
    exact ((ContinuousLinearMap.proj i : Extra n →L[ℝ] ℝ).analyticAt x.2).comp analyticAt_snd

private theorem polynomial_analytic (P : MvPolynomial (Axis n) ℝ) (x : Space n) :
    AnalyticAt ℝ (fun y => MvPolynomial.aeval (fun i => component i y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
    exact analyticAt_const
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.mul (component_analytic i x)

theorem polynomial_germ_iff (h : Power.Accepts e F) :
    PolynomialGerm F ↔ PolynomialField F := by
  obtain ⟨A,hA⟩ := h.2
  constructor
  · intro hf i
    obtain ⟨P,hP⟩ := hf i
    have hs : AnalyticOnNhd ℝ (fun x => component i (F x)) Set.univ :=
      fun x hx => (component_analytic i (F x)).comp (Average.analytic_field hA x hx)
    have he := hs.eq_of_eventuallyEq (fun x _ => polynomial_analytic P x) hP
    refine ⟨P,fun x => ?_⟩
    have hx : (fun j => component j (Pad.split x)) = x := by
      funext j
      cases j <;> rfl
    simpa only [hx] using congrFun he (Pad.split x)
  intro hf i
  obtain ⟨P,hP⟩ := hf i
  refine ⟨P,Eventually.of_forall fun x => ?_⟩
  exact hP (fun j => component j x)

/-- This promise depends only on the accepted local series. -/
def Promised (n k e : ℕ) :=
  ∃ F : Space n → Space n, Accepts e F ∧ ¬ PolynomialGerm F ∧ Gaussian.ZeroJet k F

theorem Accepts.promised (h : Accepts e F) :
    Promised n k e ↔ ¬ PolynomialGerm F ∧ Gaussian.ZeroJet k F := by
  constructor
  · rintro ⟨G,hG,hp,hz⟩
    have he := hG.germ h
    exact ⟨(polynomial_germ_congr he).not.mp hp,(zero_jet_congr he).mp hz⟩
  exact fun ⟨hp,hz⟩ => ⟨F,h,hp,hz⟩

end Stability.LocalTaylor
