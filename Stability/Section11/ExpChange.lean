import Stability.Section11.Damping
import Stability.Section11.ExpList

/-! ## The nonpolynomial part of Theorem 1.1

Restriction to the affine line with the first coordinate equal to −t
sends the transformed field to a polynomial times exp(−t). -/
noncomputable section
namespace Stability.ExpList
open Plane Pad Power LocalFlow Filter Topology

variable {n : ℕ} {F : Space n → Space n}

def axis (x : Space n) (t : ℝ) (i : Axis n) : ℝ :=
  if i = Sum.inl 0 then -t else component i x

theorem line (x : Space n) (P : MvPolynomial (Axis n) ℝ) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = MvPolynomial.aeval (axis x t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add P Q ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul_X P i ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases h : i = .inl 0
    · exact ⟨p * (-Polynomial.X),by simp [hp,axis,h]⟩
    exact ⟨p * Polynomial.C (component i x),by simp [hp,axis,h]⟩

theorem not_poly (hp : PolynomialField F) (hn : F ≠ 0) : ¬ PolynomialField (transform F) := by
  intro hg
  apply hn
  funext x
  have eq (i : Axis n) : component i (F x) = 0 := by
    obtain ⟨P,hP⟩ := hp i
    obtain ⟨Q,hQ⟩ := hg i
    obtain ⟨p,he⟩ := line x P
    obtain ⟨q,hf⟩ := line x Q
    have h (t : ℝ) : q.eval t = p.eval t / Real.exp t := by
      rw [hf,he,← hP,← hQ,div_eq_mul_inv,← Real.exp_neg,mul_comm]
      have h₁ : (Pad.split (axis x t)).1 0 = -t := by simp [Pad.split,axis]
      unfold transform
      rw [h₁]
      cases i <;> rfl
    have ht : Tendsto (fun t : ℝ => q.eval t) atTop (𝓝 0) := by
      simp_rw [h]
      exact p.tendsto_div_exp_atTop
    have hd : q.degree ≤ 0 := by
      by_contra! hd
      obtain ⟨t,h₁,h₂⟩ := (((q.abs_tendsto_atTop hd).eventually (eventually_gt_atTop 1)).and
        (ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)))).exists
      exact h₁.not_ge h₂.le
    have hq (t : ℝ) : q.eval t = 0 := by
      rw [Polynomial.eq_C_of_degree_le_zero hd] at ht ⊢
      simp only [Polynomial.eval_C] at ht ⊢
      exact tendsto_nhds_unique tendsto_const_nhds ht
    have hx : Pad.split (axis x (-x.1 0)) = x := by
      ext j
      · fin_cases j <;> simp [Pad.split,axis,component]
      · simp [Pad.split,axis,component]
    have hz := hq (-x.1 0)
    rw [h,he,← hP,hx] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (Real.exp_pos _).ne'
  exact Prod.ext (funext fun j => eq (.inl j)) (funext fun j => eq (.inr j))

theorem stability (hf : ContDiff ℝ 1 F) (hz : F 0 = 0) :
    (ODE.LS (transform F) ↔ ODE.LS F) ∧ (ODE.LAS (transform F) ↔ ODE.LAS F) ∧
    (ODE.GAS (transform F) ↔ ODE.GAS F) := by
  let c := fun x : Space n => Real.exp (x.1 0)
  have hc : ContDiff ℝ 1 c := by unfold c; fun_prop
  have hg : LocallyLipschitz (transform F) := (hc.smul hf).locallyLipschitz
  have hg₀ : transform F 0 = 0 := by simp [transform,hz]
  have hr := (speed_change hf.locallyLipschitz hz hg hg₀ hc.continuous
    (fun _ => Real.exp_pos _) (fun _ => rfl)).1.symm
  have ha := realizes_lip hf.locallyLipschitz hz
  have hb := realizes_lip hg hg₀
  exact ⟨hb.ls.symm.trans (hr.ls.trans ha.ls),hb.las.symm.trans (hr.las.trans ha.las),
    hb.gas.symm.trans (hr.gas.trans ha.gas)⟩

end Stability.ExpList
