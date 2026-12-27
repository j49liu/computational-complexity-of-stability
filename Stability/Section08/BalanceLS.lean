import Stability.Section08.Balance
import Stability.Section08.ArcStability
import Stability.Section08.PositiveRay
import Stability.Section08.PositiveClock

/-! # Lyapunov stability with a variable scalar clock -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {V : E → ℝ} {x : ℝ → E} {z : ℝ → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem Energy.stable (H : Energy f V) (hf : LocallyLipschitz f)
    (hc : Continuous V) (hV : ∀ p, 0 ≤ V p) (hz : V 0 = 0)
    (hG : LocallyLipschitz (field f V)) (h : Controlled f V) :
    ODE.LS (field f V) := by
  apply (arc_stability hG (by simp [field,hz])).mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := h (ε/2) (by positivity)
  obtain ⟨η,hη,hl⟩ := H.small (lt_min hδ (by positivity : 0 < ε/2))
  refine ⟨η,hη,fun v b hb hv hdv => ?_⟩
  let x (t : ℝ) := (v t).1
  let z (t : ℝ) := (v t).2
  have hx (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt x (z t • f (x t)) t := (hdv t ht).fst
  have hdz (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt z (V (x t)) t := (hdv t ht).snd
  obtain ⟨a,ha,h₁,h₂⟩ := H.split hV hb hx hdz
  have ha' := h₁.trans_lt (hl _ hv)
  have hlo := H.lower (x a)
  have hu : min δ (ε/2) ≤ ε/2 := min_le_right _ _
  have hp : 0 < min δ (ε/2) := lt_min hδ (by positivity)
  have hs : ‖x a‖ < min δ (ε/2) := by nlinarith [sq_nonneg (z a)]
  have hs' : z a ^ 2 < (ε/2)^2 := by nlinarith [sq_nonneg ‖x a‖]
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_lt]
  change ‖x b‖ < ε ∧ -ε < z b ∧ z b < ε
  rcases h₂ with rfl | h₂
  · exact ⟨by linarith,by nlinarith,by nlinarith⟩
  obtain ⟨γ,hγ,hb'⟩ := hd _ (hs.trans_le (min_le_left _ _))
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.1
  obtain ⟨T,hT,h₃,h₄⟩ := positive_clock hf hc ha.2 h₂
    (fun t ht => hx t (hsub ht)) (fun t ht => hdz t (hsub ht)) hγ
  obtain ⟨h₅,h₆⟩ := hb' T hT
  rw [h₃]
  have : z b ^ 2 < ε^2 := by nlinarith
  exact ⟨by linarith,by nlinarith,by nlinarith⟩


theorem controlled_of_stable (hf : LocallyLipschitz f)
    (hc : Continuous V) (hV : ∀ p, 0 ≤ V p) (hz : V 0 = 0)
    (hG : LocallyLipschitz (field f V)) (h : ODE.LS (field f V)) :
    Controlled f V := by
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := h ε he
  refine ⟨δ,hδ,fun p hp => ?_⟩
  have hi : ‖(p,δ/2)‖ < δ := by
    rw [Prod.norm_def,max_lt_iff,Real.norm_of_nonneg (by positivity : 0 ≤ δ/2)]
    exact ⟨hp,by linarith⟩
  obtain ⟨hl,hb⟩ := hs _ hi
  obtain ⟨v,hv,hd⟩ := full_solution hG (by simp [field,hz]) hl
  let x (t : ℝ) := (v t).1
  let z (t : ℝ) := (v t).2
  have hx (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x (z t • f (x t)) t := (hd t ht).fst
  have hdz (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (V (x t)) t := (hd t ht).snd
  have hz₀ : 0 < z 0 := by simp [z,hv,hδ]
  obtain ⟨γ,hγ,hγ'⟩ := positive_ray hV hz₀ hx hdz
  refine ⟨γ,by simpa only [x,hv] using hγ,fun T hT => ?_⟩
  obtain ⟨t,ht,hx',ht'⟩ := hγ' T hT
  have heq := positive_clock_exact hf hc ht (fun s h => ray_nonneg hV hz₀ hdz s h.1)
    (fun s h => hx s h.1) (fun s h => hdz s h.1) hγ
  rw [ht'] at heq
  have hlt := hb v ⟨hv,fun s h => (hd s h).hasDerivWithinAt⟩ t ht
  have hxlt : ‖x t‖ < ε := (norm_fst_le _).trans_lt hlt
  have hzlt : |z t| < ε := (norm_snd_le _).trans_lt hlt
  rw [← hx']
  have hsq := pow_lt_pow_left₀ hzlt (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hsq
  exact ⟨hxlt,by linarith [sq_nonneg (z 0)]⟩

theorem Energy.ls_iff (H : Energy f V) (hf : LocallyLipschitz f)
    (hc : Continuous V) (hV : ∀ p, 0 ≤ V p) (hz : V 0 = 0)
    (hG : LocallyLipschitz (field f V)) :
    ODE.LS (field f V) ↔ Controlled f V :=
  ⟨controlled_of_stable hf hc hV hz hG,H.stable hf hc hV hz hG⟩

end Stability.Uniform.Balance
