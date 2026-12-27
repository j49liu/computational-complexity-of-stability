import Stability.Section08.TubeTransfer
import Stability.Section08.LowDegrees
import Stability.Section08.Radial

/-! # The remaining angular hypotheses for the cubic construction -/
noncomputable section
namespace Stability.Uniform
open Set Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S Z : Set E} {A D : E → E} {W R : E → ℝ} {u : ℝ → E} {a b T : ℝ}

namespace Balance
open Plane
variable {f : E → E} {V : E → ℝ} {H : Energy f V}

open Filter Topology

theorem Energy.unit_bounds (H : Energy f V) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x, H.Q x = 1 → 1/b ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
  have hl : ∀ᶠ p in 𝓝 (0:E), H.Q p < 1 :=
    H.smooth.continuous.continuousAt.eventually (gt_mem_nhds (by rw [H.zero]; norm_num))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨max 1 (1/δ),le_max_left _ _,fun x hx => ?_⟩
  have hδx : δ ≤ ‖x‖ := by
    by_contra! h
    exact hx.not_lt (hb (by rwa [dist_zero_right]))
  refine ⟨?_,le_max_of_le_left (by nlinarith [H.lower x])⟩
  have he := one_div_le_one_div_of_le (by positivity : 0 < 1/δ) (le_max_right 1 (1/δ))
  rw [one_div_one_div] at he
  exact he.trans hδx

def Unbounded (Q : E → ℝ) (f : E → E) :=
  ∀ L : ℝ, ∃ q, Angular Q (angularField Q f) q ∧
    ∃ t, 0 ≤ t ∧ L < ∫ s in (0:ℝ)..t, radialRate Q f (q s)

theorem Energy.unstable (hQ : ContDiff ℝ 1 H.Q)
    (hf : LocallyLipschitz f) (hh : Homogeneous 3 f)
    (hu : Unbounded H.Q f) : ¬ ODE.LS f := by
  intro hs
  have he (x : E) (_hx : H.Q x = 1) :
      f x = (1 : ℝ) • (angularField H.Q f x + radialRate H.Q f x • x) := by
    rw [angularField,sub_add_cancel,one_smul]
  have hr : Continuous (radialRate H.Q f) :=
    ((hQ.continuous_fderiv one_ne_zero).clm_apply hf.continuous).div_const _
  obtain ⟨L,hL⟩ := radial_necessary hf hh (by decide) continuous_const
    (fun _ _ => by norm_num) he H.unit_bounds
    (fun _ hq => hr.comp (continuous_iff_continuousAt.mpr fun t => (hq.2 t).continuousAt)) hs
  obtain ⟨q,hq,t,ht,hl⟩ := hu L
  exact hl.not_ge (hL q hq t ht)

open Pad Power

/-- A sufficient criterion for the low-degree part of Theorem 8.2.
TensorSource also permits the comparison before reindexing the variables. -/
theorem of_tubes {n : ℕ} (i k : ℕ → ℕ) (hi : Primrec i) (hk : Primrec k)
    (hd : ∀ e, Poly.Domain n 3 (i e)) (hh : ∀ e, Homogeneous 3 (Poly.field n (i e)))
    (hv : ∀ e (c : ℝ) x, loss n (k e) (c • x) = c^4 * loss n (k e) x)
    (hp : ∀ e x, 0 ≤ loss n (k e) x)
    (H : ∀ e, Energy (Poly.field n (i e)) (loss n (k e)))
    (hQ : ∀ e, ContDiff ℝ 1 (H e).Q)
    (hs : ∀ e (c : ℝ) x, (H e).Q (c • x) = c^2 * (H e).Q x)
    (hfin : ∀ e, Index.FiniteSection e →
      ∃ Z D W, Nonempty (Tube {x | (H e).Q x = 1} Z
        (angularField (H e).Q (Poly.field n (i e))) D W
        (reward (H e).Q (Poly.field n (i e)) (loss n (k e)))))
    (hinf : ∀ e, ¬ Index.FiniteSection e → Unbounded (H e).Q (Poly.field n (i e))) :
    Source n := by
  refine ⟨i,k,hi,hk,fun e => ⟨⟨hd e,hh e,hv e,hp e,⟨H e⟩⟩,?_,?_⟩⟩
  · intro h
    obtain ⟨Z,D,W,⟨G⟩⟩ := hfin e h
    have hf := (Poly.name n (i e)).locallyLipschitz
    have ha := Energy.from_tube (hQ e) (hs e) hf (hh e) (hv e) G
    exact ha.controlled hf (hd e).1 loss_smooth.continuous (hp e)
  intro h
  by_contra he
  exact Energy.unstable (hQ e) (Poly.name _ _).locallyLipschitz (hh e) (hinf e he) h

end Balance
end Stability.Uniform
