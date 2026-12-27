import Stability.Section08.TubeGrowth
import Stability.Section08.ArcZero
import Stability.Section08.Normalize
import Stability.Section08.BalanceControl

/-! # Physical energy estimates from angular comparison

Only the scalar reward on the unit sphere enters the angular estimate.
The coefficient multiplying the energy in physical time has an extra
factor equal to the squared radius. -/
noncomputable section
namespace Stability.Uniform
open Set Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S Z : Set E} {A D : E → E} {W R : E → ℝ} {u : ℝ → E} {a b T : ℝ}

namespace Balance
open Plane
variable {f : E → E} {V : E → ℝ} {H : Energy f V}

def reward (Q : E → ℝ) (f : E → E) (V : E → ℝ) (x : E) :=
  max 0 (2 * radialRate Q f x + V x)

private theorem scaled_reward (hQ : ContDiff ℝ 1 H.Q)
    (hs : ∀ (c : ℝ) x, H.Q (c • x) = c^2 * H.Q x)
    (hf : Homogeneous 3 f) (hv : ∀ (c : ℝ) x, V (c • x) = c^4 * V x)
    (x : E) (hp : 0 < H.Q x) :
    fderiv ℝ H.Q x (f x) + V x ≤
      H.Q x * reward H.Q f V ((√(H.Q x))⁻¹ • x) * H.Q x := by
  rw [reward,radialRate_scale hQ hs hf,hv,radialRate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le) hp.le)
  have h : (√(H.Q x))^4 = H.Q x ^ 2 := by
    rw [show 4 = (2:ℕ)*2 by decide,pow_mul,Real.sq_sqrt hp.le]
  rw [inv_pow,h]
  field_simp
  exact le_of_eq (by ring)

theorem Energy.from_tube (hQ : ContDiff ℝ 1 H.Q)
    (hs : ∀ (c : ℝ) x, H.Q (c • x) = c^2 * H.Q x)
    (hf : LocallyLipschitz f) (hh : Homogeneous 3 f)
    (hv : ∀ (c : ℝ) x, V (c • x) = c^4 * V x)
    (G : Tube {x | H.Q x = 1} Z (angularField H.Q f) D W (reward H.Q f V)) :
    H.Allowance G.cap := by
  have hz : f 0 = 0 := by simpa using hh 0 0
  have hz' : V 0 = 0 := by simpa using hv 0 0
  intro v T ht hd
  rcases arc_zero_or_nonzero hf hz ht hd with h | h
  · exact ⟨fun _ => 0,continuous_const,by simpa using G.cap_nonneg,
      fun t h' => by simp [h t h',hz,hz']⟩
  have hp (t : ℝ) (ht' : t ∈ Icc 0 T) : 0 < H.Q (v t) :=
    (pow_pos (norm_pos_iff.mpr (h t ht')) 2).trans_le (H.lower _)
  obtain ⟨U,u,hU,hu,hd',he⟩ := normalize_arc hQ hs hh ht hd hp
  let y (t : ℝ) := v (max 0 (min T t))
  have hy : Continuous y :=
    (HasDerivAt.continuousOn hd).comp_continuous
      (show Continuous (fun t => max 0 (min T t)) by fun_prop)
      (fun t => ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩)
  have hy' (t : ℝ) (ht' : t ∈ Icc 0 T) : y t = v t := by
    simp only [y,min_eq_right ht'.2,max_eq_right ht'.1]
  have hq := H.smooth.continuous.comp hy
  have hn (s : ℝ) : 0 < H.Q (y s) :=
    hp _ ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  let r (t : ℝ) := H.Q (y t) * reward H.Q f V ((√(H.Q (y t)))⁻¹ • y t)
  have hc : Continuous r := hq.mul (G.cont.comp
    ((hq.sqrt.inv₀ fun t => (Real.sqrt_pos.mpr (hn t)).ne').smul hy))
  refine ⟨r,hc,?_,fun t ht' => ?_⟩
  · have hsame : (∫ t in (0:ℝ)..T, r t) =
        ∫ t in (0:ℝ)..T, H.Q (v t) * reward H.Q f V ((√(H.Q (v t)))⁻¹ • v t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact fun t ht' => by simp only [r,hy' t ht']
    rw [hsame,he _ G.cont]
    exact G.growth hU hu hd'
  exact ⟨mul_nonneg (hn _).le (le_max_left _ _),
    by unfold r; rw [hy' t ht']; exact scaled_reward hQ hs hh hv _ (hp t ht')⟩

end Balance
end Stability.Uniform
