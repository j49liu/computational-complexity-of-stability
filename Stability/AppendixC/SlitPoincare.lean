import Stability.AppendixC.SlitSeed

/-! # Scalar return map for the invariant graph

With the angle of z as the new time variable, the radial equation
is scalar and continuously differentiable on the closed rectangle.
The flow estimate of Grönwall therefore applies to any selection of
trajectories, without assuming continuity of the selection. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open scoped NNReal

variable {p q C a b d : ℝ} {F J : ℂ → ℂ}

def radius (p x : ℝ) := x/(1+p*x)

def point (p t x : ℝ) := logPoint (log (radius p x)) (2*t)

def driver (p q C : ℝ) (J : ℂ → ℂ) (t x : ℝ) :=
  2*(1+p*x) * radial q C x
    ((1-q)/(1+‖H p q (point p t x) * J (point p t x)‖^2))

theorem driver_smooth (hp : 0 < p) (ha : 0 < a)
    (hJ : ∀ z, HasDerivAt J (kernel p q F z) z) :
    ContDiffOn ℝ 1 (fun y : ℝ × ℝ => driver p q C J y.1 y.2)
      (Icc (0:ℝ) d ×ˢ Icc a b) := by
  have hu : Differentiable ℂ (fun w => H p q w * J w) :=
    fun w => (solution hJ w).differentiableAt
  have hu' : ContDiff ℝ 1 (fun w => H p q w * J w) :=
    hu.contDiff.restrict_scalars ℝ
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hy' : 0 < y.2 := ha.trans_le hy.2.1
  have hpt : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => point p y.1 y.2) y := by
    have h₁ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => log (radius p y.2)) y := by
      unfold radius
      fun_prop (disch := positivity)
    have h₂ : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => 2*y.1) y := by fun_prop
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y h₁).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp y h₂).mul contDiffAt_const)
  have hn := (hu'.contDiffAt.comp y hpt).norm_sq ℝ
  simp only [Function.comp_def] at hn
  have ht := (contDiffAt_const (c := (1-q))).div
    ((contDiffAt_const (c := (1:ℝ))).add hn) (by positivity)
  unfold driver radial
  fun_prop (disch := positivity)

theorem return_cont {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (fun y : ℝ × ℝ => v y.1 y.2) (Icc (0:ℝ) d ×ˢ Icc a b))
    (hd : 0 ≤ d)
    (hi : ∀ x ∈ Icc a b, f x 0 = x)
    (hf : ∀ x ∈ Icc a b, ∀ t, 0 ≤ t → HasDerivAt (f x) (v t (f x t)) t)
    (hm : ∀ x ∈ Icc a b, ∀ t, 0 ≤ t → f x t ∈ Icc a b) :
    ContinuousOn (fun x => f x d) (Icc a b) := by
  obtain ⟨K,hK⟩ := hv.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have hv' : ∀ t ∈ Ico (0:ℝ) d, LipschitzOnWith K (v t) (Icc a b) := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    have hh := hK.dist_le_mul (t,x) ⟨ht',hx⟩ (t,y) ⟨ht',hy⟩
    simpa [Prod.dist_eq] using hh
  have hc : ∀ x ∈ Icc a b, ContinuousOn (f x) (Icc 0 d) :=
    fun x hx t ht => (hf x hx t ht.1).continuousAt.continuousWithinAt
  apply LipschitzOnWith.continuousOn (K := ⟨exp (K*(d-0)),(exp_pos _).le⟩)
  refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
  have he := dist_le_of_trajectories_ODE_of_mem (s := fun _ => Icc a b)
    hv' (hc x hx) (fun t ht => (hf x hx t ht.1).hasDerivWithinAt)
    (fun t ht => hm x hx t ht.1) (hc y hy) (fun t ht => (hf y hy t ht.1).hasDerivWithinAt)
    (fun t ht => hm y hy t ht.1) le_rfl d (right_mem_Icc.mpr hd)
  rwa [hi x hx,hi y hy,mul_comm] at he

theorem fixed_return {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (fun y : ℝ × ℝ => v y.1 y.2) (Icc (0:ℝ) d ×ˢ Icc a b))
    (hd : 0 ≤ d) (hab : a ≤ b)
    (hi : ∀ x ∈ Icc a b, f x 0 = x)
    (hf : ∀ x ∈ Icc a b, ∀ t, 0 ≤ t → HasDerivAt (f x) (v t (f x t)) t)
    (hm : ∀ x ∈ Icc a b, ∀ t, 0 ≤ t → f x t ∈ Icc a b) :
    ∃ x ∈ Icc a b, f x d = f x 0 := by
  have hc := (return_cont hv hd hi hf hm).sub continuousOn_id
  have ha := hm a (left_mem_Icc.mpr hab) d hd
  have hb := hm b (right_mem_Icc.mpr hab) d hd
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab hc (show (0:ℝ) ∈ Icc (f b d-b) (f a d-a)
    from ⟨sub_nonpos.mpr hb.2,sub_nonneg.mpr ha.1⟩)
  exact ⟨x,hx,(sub_eq_zero.mp he).trans (hi x hx).symm⟩

end Stability.Slit
