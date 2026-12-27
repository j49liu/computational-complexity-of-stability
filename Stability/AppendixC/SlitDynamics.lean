import Stability.AppendixC.SlitTrajectory
import Stability.AppendixC.SlitAnnulus

/-! # Convergence of the projected noninteger trajectories -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)
open scoped ComplexConjugate
variable {p q C : ℝ} {F : ℂ → ℂ} {v W ζ : ℝ → ℂ} {s u : ℝ → ℝ}

theorem translate_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {a t : ℝ} {d : X} (h : HasDerivAt f d (a+t)) :
    HasDerivAt (fun x => f (a+x)) d t := by
  simpa only [Function.comp_def,one_smul] using h.scomp t ((hasDerivAt_id' t).const_add a)

theorem Radial.noninteger (h : Radial C q s u) (hp : 0 < p) (hl : q = 1/(1+p))
    (hn : ∀ n : ℤ, p ≠ n)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z))
    (hu : ∀ t, 0 ≤ t → u t = (1-q)/(1+‖W t‖^2))
    (hv : ContinuousOn v (Ici 0)) (hω : ∀ t, 0 ≤ t → (v t).im = 1/(1+p*s t))
    (hz : ∀ t, 0 ≤ t → ‖ζ t‖ = s t/(1+p*s t))
    (hdz : ∀ t, 0 ≤ t → HasDerivAt ζ (ζ t * v t) t)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W
      (((p + (strength q:ℂ) / ζ t)*W t + ((1-q:ℝ):ℂ) * (1-I*F (ζ t)))*v t) t) :
    Tendsto s atTop (𝓝 0) := by
  by_contra hne
  obtain ⟨hq,a,ha,hb⟩ := h.annulus hne
  have hsmall : Small p q := ⟨hp,hl,hq⟩
  have hq₀ := h.label
  have hn' : ∀ t, 0 ≤ t → 0 ≤ a+t := fun t ht => add_nonneg ha ht
  have hl' : ∀ t, 0 ≤ t → a ≤ a+t := fun t ht => le_add_of_nonneg_right ht
  refine annulus_exclusion (s := fun t => s (a+t)) (u := fun t => u (a+t))
    (W := fun t => W (a+t)) (ζ := fun t => ζ (a+t)) (v := fun t => v (a+t))
    (δ := q^4/3) hsmall hn hf hF hr h.cost (by positivity) (fun t ht => (hb _ (hl' t ht)).1)
    (fun t ht => translate_deriv (h.deriv _ (hn' t ht))) (fun t ht => hu _ (hn' t ht))
    (hv.comp (show ContinuousOn (fun t => a+t) (Ici 0) by fun_prop)
      (fun t ht => hn' t ht)) ?_ ?_
    (fun t ht => translate_deriv (hdz _ (hn' t ht))) (fun t ht => translate_deriv (hW _ (hn' t ht)))
  · intro t ht
    rw [hω _ (hn' t ht)]
    exact (hsmall.annulus (hb _ (hl' t ht))).1
  intro t ht
  rw [hz _ (hn' t ht)]
  exact (hsmall.annulus (hb _ (hl' t ht))).2

theorem Radial.transverse_zero (h : Radial C q s u) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ t, a ≤ t → u t = 0) : Tendsto s atTop (𝓝 0) := by
  have hq := h.label
  refine h.tends ha (d := q^4) (by positivity) (fun t ht => ?_)
  refine le_trans ?_ (rate_bound (h.pos t (ha.trans ht)))
  rw [hu t ht,mul_zero,sub_zero]
  linarith [show 0 ≤ q^4 by positivity]

end Stability.Slit
