import Plane.SeriesSparse
import Plane.PadSeriesIndex
import Plane.CubeConjugacy

/-! # Hardness at the endpoint of the Euclidean growth bound

The first two coordinates rotate with a possible radial damping term.
The remaining coordinates decay at rate ten. The Taylor decoder works
in product coordinates. The bound in the promise uses the Euclidean
sum of squares, since the constant one depends on the norm.
-/
noncomputable section
namespace Stability.Nonexpansion
open Plane Plane.Euler.Net Plane.Pad Plane.Pad.Power
open Plane.Escape (coords)

variable {n : ℕ}

def energy (x : Pt × Extra n) : ℝ :=
  ‖coords.symm x.1‖ ^ 2 + ∑ i, (x.2 i) ^ 2

/-- The global promise, including existence from every initial point. -/
def Admissible (F : Pt × Extra n → Pt × Extra n) : Prop :=
  (∀ x, F x = 0 ↔ x = 0) ∧
    ∀ x, (∃ γ, ODE.Solves F x γ) ∧
      ∀ γ, ODE.Solves F x γ → ∀ t, 0 ≤ t → energy (γ t) ≤ energy x

def Valid (n e : ℕ) := ∃ F, Accepts (n := n) e F ∧ Admissible F

def Local (n e : ℕ) := ∃ F, Accepts (n := n) e F ∧ ODE.LAS F

private theorem planar {A : ℝ → ℝ} (ha : ContDiff ℝ 1 A)
    (hs : ∀ s, 0 ≤ s → A s ≤ 0) (x : Pt) :
    ∃ γ, ODE.Solves (pointField (Radial.field A)) x γ ∧
      ∀ t, 0 ≤ t → ‖coords.symm (γ t)‖ ≤ ‖coords.symm x‖ := by
  let z := coords.symm x
  have hl := Radial.line_lip ha
  have h₁ : 0 ≤ Radial.line A 0 := by simp [Radial.line]
  have h₂ : Radial.line A ‖z‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hs _ (sq_nonneg _)) (norm_nonneg _)
  have hz : ‖z‖ ∈ Set.Icc 0 ‖z‖ := ⟨norm_nonneg _, le_rfl⟩
  obtain ⟨γ,hγ⟩ := Scalar.exists_trajectory_of_trap hl h₁ h₂ hz
  obtain ⟨u,hu,he⟩ := Radial.direction z
  have h : ODE.Solves (Radial.field A) z (Radial.spin u γ) := he ▸ Radial.lift hu hγ
  refine ⟨coords ∘ Radial.spin u γ, ⟨by simp [h.1,z],fun t ht => ?_⟩,fun t ht => ?_⟩
  · simp only [Function.comp_apply,pointField_coords]
    exact coords.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
  obtain ⟨hlo,hhi⟩ := hγ.confined hl h₁ h₂ hz ht
  simpa only [Function.comp_apply,coords.symm_apply_apply,Radial.norm_spin hu,abs_of_nonneg hlo]
    using hhi

theorem padded {A : ℝ → ℝ} (ha : ContDiff ℝ 1 A)
    (hs : ∀ s, 0 ≤ s → A s ≤ 0) :
    Admissible (field n (pointField (Radial.field A))) := by
  refine ⟨sole n (fun z => by simp [pointField,Radial.sole]),fun x => ?_⟩
  obtain ⟨γ,hγ,hb⟩ := planar ha hs x.1
  refine ⟨⟨_,lift hγ x.2⟩,fun η hη t ht => ?_⟩
  obtain ⟨hp,hd⟩ := project hη
  have he : (η t).1 = γ t := hp.unique hγ (point_lip (Radial.regular ha).locallyLipschitz) ht
  rw [energy,energy,he,hd t ht]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2) ?_
  apply Finset.sum_le_sum
  intro i _
  rw [decay,Pi.smul_apply,smul_eq_mul,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)))

private theorem sparse (e : ℕ) (s : ℝ) (hs : 0 ≤ s) : (-Taylor.series e) s ≤ 0 := by
  by_cases h : Scalar.Machine.Predicate e
  · obtain ⟨k,hk⟩ := (Scalar.Machine.halts_iff_first e).mp h
    rw [Pi.neg_apply,Taylor.on_first hk]
    exact neg_nonpos.mpr (by positivity)
  simp [Taylor.on_diverge h]

/-- The halting reduction preserves the unique equilibrium and the sharp
Euclidean growth bound on positive and negative instances. -/
theorem hard (n : ℕ) : Hard REPred (Valid n) (Local n) := by
  obtain ⟨g,hg,h⟩ := Series.sparse_las
  obtain ⟨v,hv,hv'⟩ := index (compile n Series.decoder)
  intro Q hQ
  obtain ⟨f,hf,hf'⟩ := Taylor.las_complete.2 Q hQ
  refine ⟨v ∘ g ∘ f,hv.to_comp.comp (hg.to_comp.comp hf),fun e => ?_⟩
  let A := -Taylor.series (K := ℝ) (f e)
  let F := field n (pointField (Radial.field A))
  have hp : Admissible F := padded (Taylor.regularity (f e)).neg (sparse (f e))
  have ht : Accepts (v (g (f e))) F := by
    obtain ⟨B,hB⟩ := (h (f e)).1.2
    exact ⟨(hp.1 0).mpr rfl,_,hv' _ _ _ (transfer n hB)⟩
  have hl : ODE.LAS F ↔ ODE.LAS (Radial.field A) :=
    (las n _).trans (Euler.Cube.conjugate_las (K := coords)
      (fun z => (pointField_coords _ z).symm)).symm
  refine ⟨⟨F,ht,hp⟩,(hf' e).trans (hl.symm.trans ⟨fun hF => ⟨_,ht,hF⟩,?_⟩)⟩
  rintro ⟨Y,hy,hY⟩
  exact hy.unique ht ▸ hY

end Stability.Nonexpansion
