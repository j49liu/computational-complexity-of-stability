import Stability.AppendixC.SlitSpace

/-! Local Lipschitz estimates away from the origin. The auxiliary
field is smooth on this domain because both denominators are positive. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space

@[local fun_prop] private theorem realCx (x : ℝ) :
    ContDiffAt ℝ 1 Complex.ofReal x := Complex.ofRealCLM.contDiff.contDiffAt

@[local fun_prop] private theorem conjCx (x : ℂ) :
    ContDiffAt ℝ 1 (starRingEnd ℂ) x := Complex.conjCLE.contDiff.contDiffAt

private theorem divide {f g : E → ℂ} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) (hx : g x ≠ 0) : ContDiffAt ℝ 1 (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hx)

set_option maxHeartbeats 1200000 in
theorem regular (C : ℝ) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 1 (aux C F) x ∧ ContDiffAt ℝ 1 (field C F) x := by
  have hF : ContDiff ℝ 1 F := (show ContDiff ℂ 1 F from hf.contDiff).restrict_scalars ℝ
  have hl : ContDiffAt ℝ 1 (fun y => (const y).L 0) x :=
    contDiffAt_fst.norm_sq ℂ
  have ha : ContDiffAt ℝ 1 (fun y => (const y).A 0) x := by
    change ContDiffAt ℝ 1 (fun y : E => ‖y.2.1‖^2 + y.2.2^2) _
    exact ((contDiffAt_fst.comp x contDiffAt_snd).norm_sq ℂ).add ((contDiffAt_snd.comp x contDiffAt_snd).pow _)
  have hs : ContDiffAt ℝ 1 (fun y => (const y).s 0) x := hl.add ha
  have hd : ContDiffAt ℝ 1 (fun y => (const y).D 0) x := ha.add (hs.mul hl)
  have hd' := (Dpos hx).ne'
  have hs' : (const x).s 0 ≠ 0 := (pos.mpr hx).ne'
  have hq : ContDiffAt ℝ 1 (fun y => (const y).q 0) x := (hs.mul hl).div hd hd'
  have ht : ContDiffAt ℝ 1 (fun y => (const y).T 0) x := contDiffAt_snd.comp x contDiffAt_snd
  have hu : ContDiffAt ℝ 1 (fun y => (const y).u 0) x := (ht.pow _).div hd hd'
  have hp : ContDiffAt ℝ 1 (fun y => (const y).P C 0) x := by
    unfold Path.P; fun_prop
  have hw : ContDiffAt ℝ 1 (fun y => (const y).ω 0) x := hl.div hs hs'
  have hg : ContDiffAt ℝ 1 (fun y => (const y).g C 0) x := by
    unfold Path.g; fun_prop
  have hv : ContDiffAt ℝ 1 (fun y => (const y).v C 0) x := by
    unfold Path.v; fun_prop
  have hz : ContDiffAt ℝ 1 (fun y => (const y).ζ 0) x := contDiffAt_fst.pow _
  have hy : ContDiffAt ℝ 1 (fun y => (const y).Y 0) x := contDiffAt_fst.comp x contDiffAt_snd
  have hM : ContDiffAt ℝ 1 (fun y => (const y).M C F 0) x := by
    have hsC : (↑((const x).s 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs'
    have hdC : (↑((const x).D 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd'
    have h₁ : ContDiffAt ℝ 1 (fun y => 1 / ((const y).s 0:ℂ)^2) x :=
      divide contDiffAt_const (((realCx _).comp x hs).pow 2) (pow_ne_zero 2 hsC)
    have h₂ := ((((realCx _).comp x hw).mul (((realCx _).comp x hs).pow 2)).mul
      ((realCx _).comp x ha)).mul ((conjCx _).comp x hz)
    have h₃ := divide h₂ (((realCx _).comp x hd).pow 4) (pow_ne_zero 4 hdC)
    have h₄ : ContDiffAt ℝ 1 (fun y => 1-Complex.I*F ((const y).ζ 0)) x :=
      contDiffAt_const.sub (contDiffAt_const.mul (hF.contDiffAt.comp x hz))
    exact ((hg.mul (h₁.add h₃)).mul hy).add
      (((divide hv ((realCx _).comp x hd) hdC).mul h₄).mul ((realCx _).comp x ht))
  have hμ : ContDiffAt ℝ 1 (fun y => (const y).μ C F 0) x := by
    exact (hp.mul (contDiffAt_const.add hw)).sub (hy.inner ℝ hM)
  have hv' : ContDiffAt ℝ 1 (aux C F) x := by
    exact ((hv.div_const 2).mul contDiffAt_fst).prodMk
      (((hμ.smul hy).add (ha.smul hM)).prodMk (hμ.mul ht))
  exact ⟨hv',((hs.pow 3).mul (hd.pow 12)).smul hv'⟩

theorem local_lip {G : E → E} (h : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 G x) :
    LocallyLipschitzOn {x | x ≠ 0} G := by
  intro x hx
  obtain ⟨K,t,ht,hk⟩ := (h x hx).exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hk⟩

end Space
end Stability.Slit
