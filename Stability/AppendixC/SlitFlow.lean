import Stability.AppendixC.SlitExistence
import Stability.AppendixC.SlitClear
import Plane.Orbit

/-! Global forward solutions and the unique equilibrium. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space
open Plane
variable {C K : ℝ} {F : ℂ → ℂ} {x : E} {X : Path}

theorem field_zero (C : ℝ) (F : ℂ → ℂ) : field C F 0 = 0 := by
  simp [field,Path.multiplier,const,Path.s,Path.A,Path.L]

theorem equilibrium (he : field C F x = 0) : x = 0 := by
  by_contra hx
  let X := const x
  have hs : 0 < X.s 0 := pos.mpr hx
  have hm : 0 < X.multiplier 0 := mul_pos (pow_pos hs _) (pow_pos (Dpos hx) _)
  have ha : aux C F x = 0 := (smul_eq_zero.mp he).resolve_left hm.ne'
  have hz : X.v C 0 / 2 * X.z 0 = 0 := congrArg Prod.fst ha
  have hl : X.L 0 = 0 := by
    rcases mul_eq_zero.mp hz with hv|hz
    · have hv' := (div_eq_zero_iff.mp hv).resolve_right (by norm_num)
      have hω : X.ω 0 = 0 := by rw [← X.v_im C,hv']; rfl
      exact (div_eq_zero_iff.mp hω).resolve_right hs.ne'
    simp [Path.L,hz]
  have hq : X.q 0 = 0 := by simp [Path.q,hl]
  have hn : X.P C 0 < 0 := by
    norm_num [Path.P,hq]
    nlinarith
  have hd : HasDerivAt (fun _ : ℝ => x) (aux C F x) 0 := by
    rw [ha]
    exact hasDerivAt_const _ _
  have he' : 2*X.P C 0*X.s 0 = 0 :=
    (derivative hd hx).unique (hasDerivAt_const _ _)
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn) hs).ne he'


theorem solves (hX : Physical C F X) : ODE.Solves (field C F) (pack X 0) (pack X) :=
  ⟨rfl,fun t ht => HasDerivAt.hasDerivWithinAt
    ((hX.z t ht).prodMk ((hX.Y t ht).prodMk (hX.T t ht)))⟩

theorem origin (C : ℝ) (F : ℂ → ℂ) :
    ODE.Solves (field C F) 0 (fun _ => 0) :=
  ⟨rfl,fun t _ => by simp only [field_zero]; exact (hasDerivAt_const _ _).hasDerivWithinAt⟩

theorem start (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) (hx : x ≠ 0) :
    ∃ X : Path, Physical C F X ∧ pack X 0 = x ∧ ∀ t, 0 ≤ t → X.s t ≤ K^2 * X.s 0 := by
  obtain ⟨X,hX,hz,hy,ht,hb⟩ := exists_physical hk hc hu hf x.1 x.2.1 x.2.2 (pos.mpr hx)
  exact ⟨X,hX,Prod.ext hz (Prod.ext hy ht),hb⟩

theorem forward (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) (x : E) : ∃ γ, ODE.Solves (field C F) x γ := by
  by_cases hx : x = 0
  · subst x; exact ⟨_,origin C F⟩
  obtain ⟨X,hX,he,_⟩ := start hk hc hu hf hx
  exact ⟨_,he ▸ solves hX⟩

end Space
end Stability.Slit
