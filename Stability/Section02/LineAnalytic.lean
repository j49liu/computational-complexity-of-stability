import Stability.Section02.LineDomain
import Stability.Section02.LocalAnalytic

/-! # Holomorphic extension of scalar Taylor programs -/
noncomputable section
namespace Stability.Line
open Plane Pad Power LocalTaylor Complexification
variable {e : ℕ} {A : ℕ → ℝ} {F : ℝ → ℝ} {D : Set ℝ}

def extension (A : ℕ → ℝ) (z : ℂ) := value (coeff A) (fun _ => z) 0

theorem extension_eq {x : ℝ} (hx : HasSum (fun j => x ^ j * A j) (F x)) :
    extension A x = (F x : ℂ) := by
  have h := Complexification.restrict
    (series (F := F) (A := A) (pair (fun _ => x)) (fun _ => hx))
  have he : embed 0 (pair (fun _ => x)) = fun _ => (x:ℂ) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact congrFun h 0

theorem extension_analytic (h : ∀ x, ‖x‖ < (R : ℝ) → HasSum (fun j => x ^ j * A j) (F x))
    {z : ℂ} (hz : ‖z‖ < R) : AnalyticAt ℂ (extension A) z := by
  have hu := local_analytic (F := field F) (A := coeff A) (R := R)
    (fun x hx => series x (fun i => h _ ((norm_select x i).trans_lt hx)))
  have hv := hu.1 (fun _ => z) (mem_ball_zero_iff.mpr ((pi_norm_const_le z).trans_lt hz))
  have hd : AnalyticAt ℂ (fun w : ℂ => fun _ : Fin (0+2) => w) z :=
    AnalyticAt.pi (fun _ => analyticAt_id)
  have ha := hv.comp hd
  have ht := ((ContinuousLinearMap.proj 0 : V 0 →L[ℂ] ℂ).analyticAt _).comp ha
  exact ht

theorem real_analytic {R : ℝ}
    (h : ∀ x, ‖x‖ < R → HasSum (fun j => x ^ j * A j) (F x)) :
    AnalyticOnNhd ℝ F (Metric.ball 0 R) := by
  intro x hx
  have hz : ‖(x:ℂ)‖ < R := by rw [Complex.norm_real]; exact mem_ball_zero_iff.mp hx
  have ha : AnalyticAt ℝ (extension A) (x:ℂ) := (extension_analytic h hz).restrictScalars
  have hb := (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt x))
  refine hb.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  simp only [Function.comp_apply,extension_eq (h y (mem_ball_zero_iff.mp hy)),
    Complex.reCLM_apply,Complex.ofReal_re]

theorem Local.analytic (h : Local e F) :
    AnalyticOnNhd ℝ F (Metric.ball 0 (radius e)) ∧
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (radius e)) ∧
      ∀ x : ℝ, ‖x‖ < radius e → H x = (F x : ℂ) := by
  obtain ⟨A,hA⟩ := h.2
  exact ⟨real_analytic hA.represents,extension A,
    fun _ hz => extension_analytic hA.represents (mem_ball_zero_iff.mp hz),
    fun _ hx => extension_eq (hA.represents _ hx)⟩

theorem Entire.analytic (h : Entire e F) :
    AnalyticOnNhd ℝ F Set.univ ∧
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H Set.univ ∧ ∀ x : ℝ, H x = (F x : ℂ) := by
  obtain ⟨A,hA⟩ := h.2
  exact ⟨fun x _ => real_analytic (fun y _ => hA.represents y) x
    (mem_ball_zero_iff.mpr (lt_add_one _)),extension A,
    fun _ _ => extension_analytic (fun y _ => hA.represents y) (lt_add_one _),
    fun x => extension_eq (hA.represents x)⟩

end Stability.Line
