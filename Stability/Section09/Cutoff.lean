import Stability.Section09.CompactFlow
import Stability.Section09.CapPath
import Plane.Orbit

/-! # Adding a positive scalar to a prescribed spherical trajectory -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Plane HGAS
variable [Fintype ι] {F : Vec ι → Vec ι} {G : Vec ι × ℝ → ℝ} {l : Vec ι → ℝ}

theorem keep_size {x : ℝ → Vec ι} {b : ℝ → ℝ} (hc : Continuous b)
    (h : ∀ y, prod y (F y) = (size y - 5) * l y) (hl : Continuous l)
    (hd : ∀ t, HasDerivAt x (b t • F (x t)) t) (h₀ : size (x 0) = 5) (t : ℝ) :
    size (x t) = 5 := by
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he (r : ℝ) : HasDerivAt (fun s => size (x s) - 5)
      (2 * b r * l (x r) * (size (x r) - 5)) r := by
    apply ((size_deriv (hd r)).sub_const 5).congr_deriv
    rw [prod_smul,h]
    ring
  have hi := scalar_linear ((continuous_const.mul hc).mul (hl.comp hx)) he t 0
  rw [h₀,sub_self,zero_mul] at hi
  exact sub_eq_zero.mp hi

theorem cutoff_pair (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : Vec ι)
    (a L : ℝ) : ∃ (v : ℝ → Vec ι) (s b : ℝ → ℝ),
    v 0 = x ∧ s 0 = a ∧ Continuous b ∧
    (∀ t, ‖v t‖ ≤ 5 → ‖s t‖ ≤ L → b t = 1) ∧
    (∀ t, HasDerivAt v (b t • F (v t)) t) ∧
    ∀ t, HasDerivAt s (b t * G (v t,s t) * s t) t := by
  let B : ContDiffBump (0 : Vec ι × ℝ) := ⟨max 5 L,max 5 L + 1,by positivity,by linarith⟩
  let J := fun p : Vec ι × ℝ => (F p.1,G p * p.2)
  have hj : ContDiff ℝ 1 J := by unfold J; fun_prop
  let P := (B : Vec ι × ℝ → ℝ) • J
  have hp : ContDiff ℝ 1 P := (B.contDiff (n := 1)).smul hj
  have hs : HasCompactSupport P := B.hasCompactSupport.smul_right
  let ϕ := compactlySupportedContDiffFlow P hp hs
  let r := fun t => ϕ t (x,a)
  have hd (t : ℝ) : HasDerivAt r (P (r t)) t :=
    compactlySupportedContDiffFlow_isIntegralCurve P hp hs _ t
  refine ⟨fun t => (r t).1,fun t => (r t).2,B ∘ r,by simp [r],by simp [r],
    B.continuous.comp (ϕ.continuous continuous_id continuous_const),?_,?_,?_⟩
  · intro t ht hu
    apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max ht hu
  · exact fun t => (ContinuousLinearMap.fst ℝ (Vec ι) ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
  · intro t
    rw [mul_assoc]
    exact (ContinuousLinearMap.snd ℝ (Vec ι) ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)

theorem scalar_over (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (h : ∀ y, prod y (F y) = (size y - 5) * l y) (hl : Continuous l)
    {x : ℝ → Vec ι} (hx : ∀ t, HasDerivAt x (F (x t)) t) (hx₀ : size (x 0) = 5)
    {a L : ℝ} (ha : 0 < a) (hL : a ≤ L) (hin : ∀ y, size y = 5 → G (y,L) < 0) :
    ∃ s : ℝ → ℝ, s 0 = a ∧ ∀ t, 0 ≤ t → HasDerivAt s (G (x t,s t) * s t) t := by
  obtain ⟨v,s,b,hv,hs,hb,h₁,hd,hg⟩ := cutoff_pair hF hG (x 0) a L
  have hy := keep_size hb h hl hd (hv ▸ hx₀)
  have hb' (t : ℝ) (ht : ‖s t‖ ≤ L) : b t = 1 :=
    h₁ t (le_of_sq_le_sq (by linarith [norm_sq_bound (v t),hy t]) (by norm_num)) ht
  have hc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hv' : Continuous v := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hp (t : ℝ) : 0 < s t := by
    have he := scalar_linear (hb.mul (hG.continuous.comp (hv'.prodMk hc))) hg t 0
    rw [he,hs]
    exact mul_pos ha (Real.exp_pos _)
  have hl' : 0 < L := ha.trans_le hL
  have hb₁ (t : ℝ) (ht : 0 ≤ t) : b t = 1 := by
    apply hb'
    rw [Real.norm_of_nonneg (hp t).le]
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (B := fun _ => L) (B' := fun _ => 0) hc.continuousOn
      (fun u _ => (hg u).hasDerivWithinAt) (hs.trans_le hL) (fun _ => hasDerivAt_const _ _)
      (fun u _ he => ?_) (right_mem_Icc.mpr ht)
    rw [hb' u (by rw [he,Real.norm_of_nonneg hl'.le]),he,one_mul]
    exact mul_neg_of_neg_of_pos (hin _ (hy u)) hl'
  have h₀ : ODE.Solves F (x 0) x := ⟨rfl,fun t _ => (hx t).hasDerivWithinAt⟩
  have h₂ : ODE.Solves F (x 0) v := by
    refine ⟨hv,fun t ht => ?_⟩
    simpa only [hb₁ t ht,one_smul] using (hd t).hasDerivWithinAt (s := Ici 0)
  refine ⟨s,hs,fun t ht => ?_⟩
  rw [h₀.unique h₂ hF.locallyLipschitz (mem_Ici.mpr ht)]
  simpa only [hb₁ t ht,one_mul] using hg t

end Stability.Reward
