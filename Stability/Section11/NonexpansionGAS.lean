import Stability.Section11.NonexpansionHard
import Stability.Section02.Tests

/-! Proposition 11.4. Use the already verified one-circle interpolation
from the planar companion in place of the infinite product. The two
constructions test the same complete predicate. The remaining coordinates
decay at rate ten. The linearized system is globally asymptotically stable
on both answers. -/
noncomputable section
namespace Stability.Nonexpansion
open Plane Plane.Euler.Net Plane.Pad Plane.Pad.Power Plane.Interpolation Scalar
open Plane.Escape (coords)
variable {n : ℕ}

def StableLinearization (F : Space n → Space n) :=
  ∃ L : Space n →L[ℝ] Space n, HasFDerivAt F L 0 ∧ ODE.GAS L

def LinearDomain (n e : ℕ) :=
  ∃ F : Space n → Space n, Accepts e F ∧ Admissible F ∧ StableLinearization F

private theorem linearization (p : Instance) (e n : ℕ) :
    StableLinearization
      (field n (pointField (Radial.field (-Uniform.radial p.w e)))) := by
  let D := ((-1:ℂ) + Complex.I) • ContinuousLinearMap.id ℝ ℂ
  let A := coords.toContinuousLinearMap.comp (D.comp coords.symm.toContinuousLinearMap)
  let L := (A.comp (ContinuousLinearMap.fst ℝ Pt (Extra n))).prod
    ((-10 : ℝ) • ContinuousLinearMap.snd ℝ Pt (Extra n))
  have hd : HasFDerivAt (Radial.field (-Uniform.radial p.w e)) D (coords.symm (0 : Pt)) := by
    rw [map_zero]
    exact Uniform.linear p.w e
  have ha : HasFDerivAt (pointField (Radial.field (-Uniform.radial p.w e))) A 0 :=
    coords.toContinuousLinearMap.hasFDerivAt.comp 0
      (hd.comp (0 : Pt) coords.symm.toContinuousLinearMap.hasFDerivAt)
  have h := ha.comp (f := Prod.fst) (0 : Space n) hasFDerivAt_fst
  refine ⟨L,h.prodMk (hasFDerivAt_snd.const_smul (-10 : ℝ)),?_⟩
  have he : (L : Space n → Space n) = field n (Series.cart (fun _ => -1)) := by
    rw [Series.cart_pointField]
    funext x
    change (coords (D (coords.symm x.1)),(-10:ℝ) • x.2) =
      (coords (Radial.field (fun _ => -1) (coords.symm x.1)),(-10:ℝ) • x.2)
    simp [D,Radial.field]
  rw [he,gas,Series.cart_gas,Radial.global_attract contDiff_const]
  exact fun _ _ => by norm_num

theorem interpolation_family (n : ℕ) (P : (Space n → Space n) → Prop)
    (hP : ∀ (p : Instance) e, P (field n (Series.cart (-Uniform.radial p.w e)))) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      (∃ F, Accepts (g e) F ∧ Admissible F ∧ StableLinearization F ∧ P F) ∧
      (Stable n (g e) ↔ Index.Total e) := by
  obtain ⟨p⟩ := exists_instance
  obtain ⟨g,hg,hs⟩ := Series.uniform_codes p
  obtain ⟨v,hv,ht⟩ := index (compile n Series.decoder)
  refine ⟨v ∘ g,hv.comp hg,fun e => ?_⟩
  let A := -Uniform.radial p.w e
  let F := field n (pointField (Radial.field A))
  have hp : Admissible F := padded (Uniform.regular p.w e).neg (by
    intro s _
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (positive p.w e s)))
  have hc : Series.Accepts (g e) (pointField (Radial.field A)) :=
    Series.cart_pointField A ▸ (hs e).1
  obtain ⟨B,hB⟩ := hc.2
  have ha : Accepts (v (g e)) F :=
    ⟨(hp.1 0).mpr rfl,_,ht _ _ _ (transfer n hB)⟩
  exact ⟨⟨_,ha,hp,linearization p e n,by
    simpa only [Series.cart_pointField] using hP p e⟩,
    ha.stable.trans ((gas n _).trans (hc.stable.symm.trans (hs e).2))⟩

/-- A primitive recursive reduction with all the promises of Proposition 11.4. -/
theorem gas_family (n : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, LinearDomain n (g e) ∧
      (Stable n (g e) ↔ Index.Total e) := by
  simpa only [and_true, LinearDomain] using
    interpolation_family n (fun _ => True) (fun _ _ => trivial)

theorem gas_complete (n : ℕ) :
    Upper PiTwo (LinearDomain n) (Stable n) ∧ Hard PiTwo (LinearDomain n) (Stable n) := by
  obtain ⟨Q,hQ,h⟩ := universal_upper n
  obtain ⟨g,hg,ha⟩ := gas_family n
  refine ⟨⟨Q,hQ,fun e he => ?_⟩,fun P hP => ?_⟩
  · obtain ⟨F,hF,_⟩ := he
    exact h e ⟨F,hF⟩
  obtain ⟨f,hf,hf'⟩ := Index.total_complete.2 P hP
  exact ⟨g ∘ f,hg.to_comp.comp hf,fun e => ⟨(ha _).1,(hf' e).trans (ha _).2.symm⟩⟩

end Stability.Nonexpansion
