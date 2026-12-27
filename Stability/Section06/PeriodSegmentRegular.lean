import Stability.Section06.PeriodSegmentWork

/-! # Regularity of the reference along embedded passages

Each point of the working set has an ambient neighborhood on which the
reference follows one prescribed loop with a smooth clock. On a pause,
including a junction of passages, a constant clock suffices. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open Tube.Motion Filter Topology
open scoped ContDiff

namespace WireEmbedding
variable {I A : Type} {b m : ℕ} {η x y : ℝ} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b} {s : Pull.System x y}
  {B : Set U} {r : U → Z} {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

theorem Agreement.local_word (h : v.Agreement s r X Y)
    (j : WireEdge p) (z : Box)
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j))) :
    ∃ τ : U → ℝ, ContDiffAt ℝ ∞ τ (v.embed j z) ∧
      ∀ᶠ q in 𝓝 (v.embed j z), r q = (word s (loops m ((wireGraph p f).action j)) (τ q)).1 := by
  obtain ⟨A,hA⟩ := v.regular j z hz.2
  have hd : HasStrictFDerivAt (v.embed j) (A : Box →L[ℝ] U) z := by
    rw [hA]
    exact (v.smooth j z hz.2).hasStrictFDerivAt (by simp)
  let g := hd.localInverse (v.embed j) A z
  have hg : ContDiffAt ℝ ∞ g (v.embed j z) :=
    (v.smooth j z hz.2).to_localInverse hd.hasFDerivAt (by simp)
  refine ⟨fun q => 16*(g q).1,contDiffAt_const.mul hg.fst,?_⟩
  rw [← hd.map_nhds_eq_of_equiv,eventually_map]
  filter_upwards [h j z hz,hd.eventually_left_inverse] with u hu he
  change g (v.embed j u) = u at he
  rw [he]
  exact hu.1

namespace Reference
variable (h : v.Reference s B r X Y)
include h

theorem local_loop : ∀ u ∈ v.work B, ∃ (i : Loop) (τ : U → ℝ), ContDiffAt ℝ ∞ τ u ∧
    ∀ᶠ q in 𝓝 u, τ q ∈ Picard.I ∧ r q = loop s i (τ q) := by
  have pause {u : U} (he : ∀ᶠ q in 𝓝 u, r q = basepoint x y) :
      ∃ (i : Loop) (τ : U → ℝ), ContDiffAt ℝ ∞ τ u ∧
        ∀ᶠ q in 𝓝 u, τ q ∈ Picard.I ∧ r q = loop s i (τ q) :=
    ⟨.base,fun _ => 0,contDiffAt_const,he.mono fun _ hq =>
      ⟨left_mem_Icc.mpr zero_le_one,hq.trans (loop_zero s .base).symm⟩⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with ⟨u,hu,rfl⟩|ht
  · obtain ⟨hu',_,ho⟩ := h.flat u hu
    exact pause (ho.mono fun _ hw => hw.1.trans hu')
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp ht
  obtain ⟨τ,hτ,he⟩ := h.agreement.local_word j z hz
  let w := loops m ((wireGraph p f).action j)
  rcases word_local s w (τ (v.embed j z)) with ⟨l,hl⟩|⟨l,i,_,_,hl⟩
  · apply pause
    filter_upwards [he,hτ.continuousAt.eventually hl] with q hq hq'
    exact hq.trans (congrArg Prod.fst hq')
  refine ⟨i,clock w l ∘ τ,(clock_smooth w l).contDiffAt.comp _ hτ,?_⟩
  filter_upwards [he,hτ.continuousAt.eventually hl] with q hq hq'
  exact ⟨clock_mem w l (τ q),hq.trans (congrArg Prod.fst hq')⟩

theorem valid_near : ∀ u ∈ v.work B, ∀ᶠ q in 𝓝 u, OnCurves (r q) ∧ r q ∈ Surface := by
  intro u hu
  obtain ⟨i,τ,_,he⟩ := h.local_loop u hu
  filter_upwards [he] with q hq
  rw [hq.2]
  have hv := (s.based i).path (τ q) hq.1
  exact ⟨⟨by simpa [loop,chart,Pull.k] using hv.one,hv.four⟩,hv.pos⟩

theorem curves : ∀ u ∈ v.work B, OnCurves (r u) :=
  fun u hu => (h.valid_near u hu).self_of_nhds.1

theorem surface : ∀ u ∈ v.work B, r u ∈ Surface :=
  fun u hu => (h.valid_near u hu).self_of_nhds.2

theorem regular {k : ℕ∞ω}
    (hs : ∀ i, ∀ t ∈ Picard.I, ContDiffAt ℝ k (loop s i) t) (hk : k ≤ ∞) :
    ∀ u ∈ v.work B, ContDiffAt ℝ k r u := by
  intro u hu
  obtain ⟨i,τ,hτ,he⟩ := h.local_loop u hu
  exact ((hs i _ he.self_of_nhds.1).comp u (hτ.of_le hk)).congr_of_eventuallyEq
    (he.mono fun _ hq => hq.2)

theorem smooth_ref : ∀ u ∈ v.work B, ContDiffAt ℝ 1 r u :=
  h.regular (fun i _ ht => chart_smooth (s.based i).path ht) (by simp)

theorem smooth₂ (hs : ∀ i, ∀ t ∈ Picard.I, ContDiffAt ℝ 2 (loop s i) t) :
    ∀ u ∈ v.work B, ContDiffAt ℝ 2 r u :=
  h.regular hs (by simp)

end Reference
end WireEmbedding
end Stability.Period.Routing.Chart.Segment
