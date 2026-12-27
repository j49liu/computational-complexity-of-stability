import Stability.Section11.Average
import Stability.Section11.AverageTruncation
import Stability.Section11.Endpoint
import Stability.Section11.NonexpansionHard

/-! # The local certificate at the nonexpansive endpoint

A strict Lyapunov function gives attraction under LS. This argument
uses no monotonicity of the max norm. At the endpoint we obtain LS
from the monotonicity of the squared Euclidean norm. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

theorem forward_shift {x : E} {γ : ℝ → E} (hγ : ODE.Solves F x γ)
    {s : ℝ} (hs : 0 ≤ s) :
    ODE.Solves F (γ s) (fun t => γ (s+t)) := by
  refine ⟨by simp,fun t ht => ?_⟩
  have hm : MapsTo (fun u => s+u) (Ici 0) (Ici 0) := fun _ hu => add_nonneg hs hu
  have hd : HasDerivWithinAt (fun u => s+u) 1 (Ici 0) t :=
    ((hasDerivAt_id' t).const_add s).hasDerivWithinAt
  simpa only [one_smul,Function.comp_def] using (hγ.2 _ (hm ht)).scomp t hd hm

theorem las_of_bounds {U : E → ℝ} {a : ℝ} {m : ℕ}
    (hs : ODE.LS F) (ha : 0 < a) (hu : AnalyticAt ℝ U 0) (hb : Bounds U F a m) :
    ODE.LAS F := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (hb.and hu.eventually_analyticAt)
  obtain ⟨δ,hδ,h⟩ := hs r hr
  refine ⟨hs,δ,hδ,?_⟩
  intro x hx
  obtain ⟨⟨γ,hγ⟩,hst⟩ := h x hx
  refine ⟨γ,hγ,Metric.tendsto_nhds.mpr ?_⟩
  have hh' (t : ℝ) (ht : 0 ≤ t) := hh (mem_ball_zero_iff.mpr (hst γ hγ t ht))
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (U ∘ γ) (slope U F (γ t)) (Ici 0) t :=
    (hh' t ht).2.differentiableAt.hasFDerivAt.comp_hasDerivWithinAt _ (hγ.2 t ht)
  intro ε hε
  obtain ⟨b,hb',hsmall⟩ := hs ε hε
  have hit : ∃ s : ℝ, 0 ≤ s ∧ ‖γ s‖ < b := by
    by_contra! hmiss
    have hp : 0 < a*b^m := by positivity
    obtain ⟨t,ht,hbig⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (eventually_gt_atTop (U (γ 0)/(a*b^m)))).exists
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (U ∘ γ) (fun r => slope U F (γ r)) ht
      (fun r hr => ((hd r hr.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun r hr => (hd r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
    simp only [Function.comp_apply,sub_zero] at he
    rw [eq_div_iff ht.ne'] at he
    have hc' := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb'.le (hmiss c hc.1.le) m) ha.le).trans (hh' c hc.1.le).1.2
    have ht' := (show 0 ≤ a*‖γ t‖^m by positivity).trans (hh' t ht.le).1.1
    linarith [mul_le_mul_of_nonneg_right hc' ht.le,(div_lt_iff₀ hp).mp hbig]
  obtain ⟨s,hs',hb''⟩ := hit
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [dist_zero_right]
  simpa using (hsmall _ hb'').2 _ (forward_shift hγ hs') (t-s) (sub_nonneg.mpr ht)

variable {n : ℕ} {f : Space n → Space n}

theorem energy_eq (x : Space n) : Nonexpansion.energy x = Endpoint.squared x := by
  rw [Nonexpansion.energy,Endpoint.squared,Fin.sum_univ_succ,Fin.sum_univ_succ]
  change _ = vec (x.1 0) (x.1 1) x.2 0 ^ 2 + (vec (x.1 0) (x.1 1) x.2 1 ^ 2 +
    ∑ i : Fin n, vec (x.1 0) (x.1 1) x.2 i.succ.succ ^ 2)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [vec,sq,add_assoc]

theorem energy_properties (n : ℕ) :
    Continuous (Nonexpansion.energy (n := n)) ∧
    Nonexpansion.energy (0:Space n) = 0 ∧ ∀ x : Space n, ‖x‖^2 ≤ Nonexpansion.energy x := by
  simp only [funext (energy_eq (n := n))]
  refine ⟨?_,by simp [Endpoint.squared],?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (sep n).symm.continuous).pow _
  intro x
  simpa only [Endpoint.squared,Endpoint.eval_energy,LinearIsometryEquiv.norm_map] using
    Endpoint.norm_le_energy ((sep n).symm x)

theorem admissible_ls (h : Nonexpansion.Admissible f) : ODE.LS f := by
  obtain ⟨hc,hz,hle⟩ := energy_properties n
  exact Endpoint.Bound.stable h.2 hc hz hle

end Stability.Average
