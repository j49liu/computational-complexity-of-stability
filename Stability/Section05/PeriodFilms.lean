import Stability.Section05.PeriodPaths

/-! # Variation of the affine response along a homotopy

Only the six parameter functions are assumed C². The differential
equation and its parameter variation are solved by the proved
fundamental-matrix lemmas. -/
noncomputable section
namespace Stability.Period.Pull
open Set Filter Topology
open scoped Matrix.Norms.Operator

abbrev Sq := ℝ × ℝ
def ds : Sq := (1,0)
def dt : Sq := (0,1)

def linked (U L R : ℝ → Mat) := ∀ s ∈ Picard.I, HasDerivAt U (R s * U s - U s * L s) s

theorem linked.comp {U V L M R : ℝ → Mat} (hu : linked U L M) (hv : linked V M R) :
    linked (fun s => V s * U s) L R := by
  intro s hs
  convert! (hv s hs).mul (hu s hs) using 1
  noncomm_ring

theorem linked.fixed {U L R : ℝ → Mat} (h : linked U L R)
    (hl : ∀ s ∈ Picard.I, L s = 0) (hr : ∀ s ∈ Picard.I, R s = 0) : U 0 = U 1 := by
  apply Angle.endpoints zero_le_one
  intro s hs
  simpa [hl _ hs,hr _ hs] using! h s hs

namespace Param

def strip (F : Param Sq) := ∀ z ∈ Picard.I ×ˢ Picard.I, F.Valid 2 z
def along (F : Param Sq) (s t : ℝ) := F.law dt (s,t)
def edge (F : Param Sq) (t s : ℝ) := F.form ds (s,t)
def changeAlong (F : Param Sq) (s t : ℝ) := fderiv ℝ (F.form dt) (s,t) ds

theorem unique_square : UniqueDiffOn ℝ (Picard.I ×ˢ Picard.I) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

variable {F : Param Sq} {s t : ℝ} (hf : F.strip)

theorem horizontal (s t : ℝ) : HasDerivAt (fun a => (a,t)) ds s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)

theorem vertical (s t : ℝ) : HasDerivAt (fun a => (s,a)) dt t :=
  (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)

include hf

theorem strip.regular (hs : s ∈ Picard.I) : Law.Regular (F.along s) :=
  regular_along (p := fun t => (s,t)) (by fun_prop)
    (fun t ht => (hf (s,t) ⟨hs,ht⟩).weaken (by norm_num)) dt

theorem strip.smooth (hs : s ∈ Picard.I) (ht : t ∈ Picard.I) (v : Sq) :
    ContDiffAt ℝ 1 (F.form v) (s,t) :=
  (Param.smooth unique_square hf (show (s,t) ∈ Picard.I ×ˢ Picard.I from ⟨hs,ht⟩) v).mat

theorem strip.transverse (hs : s ∈ Picard.I) (ht : t ∈ Picard.I) :
    HasDerivAt (fun r => F.edge r s) (F.changeAlong s t + mat (F.along s t) * F.edge t s -
      F.edge t s * mat (F.along s t)) t := by
  have he := curvature unique_square hf (show (s,t) ∈ Picard.I ×ˢ Picard.I from ⟨hs,ht⟩) dt ds
  change HasDerivAt (F.form ds ∘ fun r => (s,r)) (fderiv ℝ (F.form dt) (s,t) ds +
    F.form dt (s,t) * F.form ds (s,t) - F.form ds (s,t) * F.form dt (s,t)) t
  rw [add_sub_assoc,← he,add_sub_cancel]
  exact ((hf.smooth hs ht ds).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (vertical s t)

theorem strip.deformation :
    linked (fun s => transport (F.along s)) (F.edge 0) (F.edge 1) := by
  intro s hs
  let A := fun r t => F.form dt (r,t)
  have hA : Variation.Joint A s := fun t ht => (hf.smooth hs ht dt).continuousAt
  have hd : Variation.Joint F.changeAlong s := fun t ht =>
    ((hf.smooth hs ht dt).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hn : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, ContDiffAt ℝ 1 (F.form dt) (r,t) := by
    apply Variation.tube
    intro t ht
    exact (hf.smooth hs ht dt).eventually (by simp)
  have hvar : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I,
      HasDerivAt (fun a => A a t) (F.changeAlong r t) r := by
    filter_upwards [hn] with r hr t ht
    exact ((hr t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
      (horizontal r t)
  have hu : ∀ᶠ r in 𝓝 s, Parallel (A r) (fundamental (A r)) := by
    filter_upwards [hn] with r hr
    apply fundamental_solves
    intro t ht
    exact ((hr t ht).continuousAt.comp (f := fun t => (r,t))
      (vertical r t).continuousAt).continuousWithinAt
  exact Parallel.variation_of_flat (U := fun r => fundamental (A r))
    (S := fun t => F.edge t s) hA hd hvar hu (fun _ ht => hf.transverse hs ht)

end Param
end Stability.Period.Pull
