import Stability.Section06.PeriodChartField
import Stability.Section05.PeriodAffine

/-! # The affine transport of a chart trajectory -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Filter Topology Set

variable {S : Set U} {F : U → Z} {X Y D : Poly} {H : Fin 3 → Poly}
    {γ : ℝ → U} {t : ℝ}

def along (F : U → Z) (γ : ℝ → U) (t : ℝ) : Law :=
  law ((F ∘ γ) t) (deriv (F ∘ γ) t)

theorem Valid.tangent (h : Valid S F) (hs : IsOpen S) (hx : γ t ∈ S)
    (hγ : DifferentiableAt ℝ γ t) :
    let z := (F ∘ γ) t
    let v := deriv (F ∘ γ) t
    Extension.Tangent (z .radius₁) (z .radius₁^4) (z .ordinate₁) (z .angle) (z .base)
      (v .radius₁) (v .ordinate₁) (v .angle) (v .base) ∧
    Extension.Tangent (z .radius₂) (z .radius₂^4/4) (z .ordinate₂) (z .angle) (z .base)
      (v .radius₂) (v .ordinate₂) (v .angle) (v .base) := by
  have hd := hasDerivAt_pi.mp ((((h.smooth hx).differentiableAt one_ne_zero).comp t hγ).hasDerivAt)
  have he := hγ.continuousAt.eventually (hs.eventually_mem hx)
  constructor
  · simpa only [div_one] using Extension.tangent_of_path (c:=1) (hd .radius₁)
      (hd .ordinate₁) (hd .angle) (hd .base) (he.mono fun s hy => by
        simpa only [div_one,Function.comp_apply] using! (h.curves _ hy).1)
  · exact Extension.tangent_of_path (hd .radius₂) (hd .ordinate₂) (hd .angle) (hd .base)
      (he.mono fun s hy => (h.curves _ hy).2)

namespace Cleared
variable (h : Cleared S F X Y D H)

include h

theorem along_deriv (hx : γ t ∈ S) {c : ℝ} (hγ : HasDerivAt γ (c • eval H (γ t)) t) :
    HasDerivAt (read X ∘ γ) ((along F γ t).row₁ (read X (γ t)) (read Y (γ t))) t ∧
    HasDerivAt (read Y ∘ γ) ((along F γ t).row₂ (read X (γ t)) (read Y (γ t))) t := by
  have dt := ((h.valid.smooth hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hγ
  obtain ⟨a,b⟩ := h.annihilate hx c
  rw [omega₁_apply,sub_eq_zero] at a
  rw [omega₂_apply,sub_eq_zero] at b
  unfold along
  rw [dt.deriv]
  constructor
  · exact a ▸ ((read_smooth X _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hγ
  · exact b ▸ ((read_smooth Y _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hγ

theorem transport (R W : Poly) (hx : ∀ t ∈ Law.segment, γ t ∈ S) (c : ℝ → ℝ)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval (boost R W H) (γ t)) t) :
    Law.Solves (along F γ) (read X ∘ γ) (read Y ∘ γ) := by
  intro t ht
  have h' := hγ t ht
  rw [eval_boost,smul_smul] at h'
  exact h.along_deriv (hx t ht) h'

theorem carries (R W : Poly) (hx : ∀ t ∈ Law.segment, γ t ∈ S)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (eval (boost R W H) (γ t)) t) :
    Law.Carries (along F γ) (read X (γ 0),read Y (γ 0)) (read X (γ 1),read Y (γ 1)) :=
  ⟨_,_,rfl,rfl,h.transport R W hx (fun _ => 1) (by simpa only [one_smul] using hγ)⟩

end Cleared
end Stability.Period.Routing.Chart
