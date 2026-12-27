import Stability.Section07.HomDecayLoss
import Stability.Section07.HomAngular

/-! # Damped gain along the chart of Theorem 7.3(ii)

The real time multiplier has a constant sign on a moving direction.
Positive speed needs only the finiteness of forward visits to the ray.
At negative speed the disk orientation gives the downward crossing test. -/

namespace Stability.Homogeneous.DampedPhase
open Set Real Filter Radial.Lift.Transport Period.Routing.Cross

variable {b : ℝ → ℝ} {δ : ℝ}

theorem of_ray {q y : ℝ → ℂ} (hq : Continuous q)
    (hy : ∀ t, HasDerivAt y (q t * y t) t) (h₀ : y 0 ≠ 0)
    (hb : ∀ t ∈ Ici 0, b t = (q t).im - δ)
    (hr : ∀ᶠ t in atTop, Ray (y t) → (q t).im < 0) :
    DampedPhase b δ (2*π) := by
  obtain ⟨θ,hd,hh⟩ := whole_phase hq hy zero_lt_one h₀
  refine Or.inr ⟨θ,fun t => (q t).im,fun t _ => by simpa using hd t,hb,?_⟩
  filter_upwards [hr] with t ht
  exact fun he => ht ((hh t).mpr (by simpa using he))

theorem of_chart {G : U → U} {Q : U → ℂ} {γ : ℝ → U} {v : ℝ → ℝ}
    (hG : Continuous G) (hQ : ContDiff ℝ 1 Q) (hv : Continuous v)
    (hm : ∀ t ∈ Ici 0, v t ≠ 0) (hz : ∀ t, Q (γ t) ≠ 0)
    (hg : ∀ t, HasDerivAt γ (v t • G (γ t)) t)
    (hb : ∀ t ∈ Ici 0, b t = v t * (logarithmic G Q (γ t)).im - δ)
    (hdisk : ∀ t ∈ Ici 0, Ray (Q (γ t)) → 0 < (logarithmic G Q (γ t)).im)
    (hf : (∀ t ∈ Ici 0, 0 < v t) → {t | 0 ≤ t ∧ Ray (Q (γ t))}.Finite) :
    DampedPhase b δ (2*π) := by
  let q (t : ℝ) := v t • logarithmic G Q (γ t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hq : Continuous q := hv.smul
    ((((hQ.continuous_fderiv one_ne_zero).clm_apply hG).comp hc).div
      (hQ.continuous.comp hc) hz)
  have hy (t) : HasDerivAt (Q ∘ γ) (q t * Q (γ t)) t := by
    unfold q
    rw [logarithmic,smul_mul_assoc,div_mul_cancel₀ _ (hz t),← map_smul]
    exact ((hQ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hg t)
  refine of_ray hq hy (hz 0) (fun t ht => by simpa [q,Complex.smul_im] using hb t ht) ?_
  by_cases h : ∀ t ∈ Ici 0, 0 < v t
  · obtain ⟨T,hT⟩ := (hf h).bddAbove
    filter_upwards [eventually_gt_atTop T,eventually_ge_atTop (0:ℝ)] with t ht h₀
    exact fun he => (ht.not_ge (hT ⟨h₀,he⟩)).elim
  push Not at h
  obtain ⟨s,hs,hs'⟩ := h
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have ht' : v t < 0 := by
    by_contra! hn
    obtain ⟨a,ha,he⟩ := isPreconnected_Ici.intermediate_value hs (mem_Ici.mpr ht)
      hv.continuousOn (show 0 ∈ Icc (v s) (v t) from ⟨hs',hn⟩)
    exact hm a ha he
  intro he
  simpa [q,Complex.smul_im] using mul_neg_of_neg_of_pos ht' (hdisk t ht he)

end Stability.Homogeneous.DampedPhase
