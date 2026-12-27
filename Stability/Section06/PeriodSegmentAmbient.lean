import Stability.Section06.PeriodSegmentOrientation

/-! # Regularity and the inspection plane on the working set

Local agreement in tube coordinates gives smoothness in ambient
coordinates by the inverse function theorem. The clock confines all
departures from the basepoint to the outgoing arm. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}


theorem base_negative (s : Pull.System x y) (hx : Branch.Small 1 x) (hy : Branch.Small 4 y) :
    Negative (basepoint x y) := by
  have h {c t : ℝ} (hs : Branch.Small c t) : Pull.height c t < 0 := by
    have hd : 0 < Branch.disc (t^4/c) 0 1 := by
      unfold Branch.disc
      linarith [hs.size]
    exact neg_neg_of_pos (Real.sqrt_pos.2 hd)
  exact ⟨(base_valid s).1,zero_lt_one,h hx,h hy⟩

theorem ambient_smooth {ι : Box → U} {z : Box}
    {F : U → ℝ × ℝ} (hs : ContDiffAt ℝ 1 ι z)
    (hi : (fderiv ℝ ι z).IsInvertible) (hf : ContDiffAt ℝ 1 (F ∘ ι) z) :
    ContDiffAt ℝ 1 F (ι z) := by
  obtain ⟨A,hA⟩ := hi
  have hd : HasFDerivAt ι (A : Box →L[ℝ] U) z := by
    rw [hA]
    exact (hs.differentiableAt one_ne_zero).hasFDerivAt
  let g := hs.localInverse hd one_ne_zero
  have he : g (ι z) = z := hs.localInverse_apply_image hd one_ne_zero
  have hg : ContDiffAt ℝ 1 g (ι z) := hs.to_localInverse hd one_ne_zero
  have h : ∀ᶠ q in 𝓝 (ι z), ι (g q) = q :=
    (hs.hasStrictFDerivAt' hd one_ne_zero).eventually_right_inverse
  have ht : ContDiffAt ℝ 1 (F ∘ ι) (g (ι z)) := he.symm ▸ hf
  exact (ht.comp (ι z) hg).congr_of_eventuallyEq (h.mono fun _ ha => congrArg F ha.symm)

theorem Flat.smooth {q : U} {a : Actions} (h : Flat a r X Y q) :
    ContDiffAt ℝ 1 (fun u => (X u,Y u)) q := by
  obtain ⟨o,ho⟩ := h
  have eq : (fun u => (X u,Y u)) =ᶠ[𝓝 q]
      (fun u => a.code (u 1-o 1) (u 0-o 0)) := ho.mono fun _ hu => hu.2
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  unfold Actions.code
  fun_prop

theorem Agreement.smooth (h : v.Agreement s r X Y)
    (j : WireEdge p) (z : Box)
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j))) :
    ContDiffAt ℝ 1 (fun u => (X u,Y u)) (v.embed j z) :=
  ambient_smooth ((v.smooth j z hz.2).of_le (by simp)) (v.regular j z hz.2)
    ((early_joint s (loops m ((wireGraph p f).action j))).contDiffAt.congr_of_eventuallyEq
      ((h j z hz).mono fun _ hu => hu.2))

theorem Agreement.strip (h : v.Agreement s r X Y)
    (j : WireEdge p) (z : Box)
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)))
    (he : v.embed j z 2 = 0) : ∀ᶠ u in 𝓝 (v.embed j z), r u = basepoint x y := by
  obtain ⟨A,hA⟩ := v.regular j z hz.2
  have hd : HasStrictFDerivAt (v.embed j) (A : Box →L[ℝ] U) z := by
    rw [hA]
    exact (v.smooth j z hz.2).hasStrictFDerivAt (by simp)
  rw [← hd.map_nhds_eq_of_equiv,eventually_map]
  have ht : ContinuousAt (fun u => v.embed j u 2) z :=
    (continuous_apply 2).continuousAt.comp (v.smooth j z hz.2).continuousAt
  filter_upwards [h j z hz,ht.eventually (gt_mem_nhds (show v.embed j z 2 < 7/32 by linarith))]
    with u hu hl
  rw [hu.1]
  by_contra hn
  exact (v.before_plane s j _ u hn).1.not_ge (le_of_lt hl)

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
