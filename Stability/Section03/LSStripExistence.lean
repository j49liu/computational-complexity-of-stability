import Stability.Section03.LSStripBounds

/-! Return maps exist on every fixed strip at sufficiently large T.
The proof first solves a bounded equation. Before the first possible
exit, the original equation and its drift estimate apply. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows

variable {w : List Letter} {H N e : ℕ} {q : Perturbation} {R : ℝ} {t : Time}

theorem driven_exists (hr : 1 ≤ R) (hd : drift w.length t < 1)
    (hq : ∀ θ (u : State), |u.1| ≤ R+1 → |q t θ u| ≤ ((t:ℝ)^N)⁻¹)
    (hs : ContDiff ℝ 1 (fun p : ℝ × State => q t p.1 p.2))
    (h : ∀ s u x, Driven w H N e t q x s u → s ≤ u → u ≤ s+c →
      |(x s).1| ≤ R → |(x u).1 - (x s).1| ≤ drift w.length t)
    (a : ℝ) (z : State) (hz : |z.1| ≤ R) :
    ∃ x, x a = z ∧ Driven w H N e t q x a (a+c) := by
  let F := perturbed w H N e t q
  let G (p : ℝ × State) := F (p.1,trim (R+1) p.2)
  have hf : LocallyLipschitz F := (angular_smooth _ _ _ _ _ hs).locallyLipschitz
  have hg : LocallyLipschitz G := hf.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    ((trim_cont _).locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz))
  obtain ⟨M,hM⟩ := angular_strip w H N e t (by linarith : 1 ≤ R+1) hq
  obtain ⟨x,hx,hv⟩ := lifted_curve G hg
    (M := M) (fun s u => hM s _ (trim_le (by linarith) u)) a z
  have hc := HasDerivAt.continuousOn hv
  have hi : |(x a).1| ≤ R := hx.symm ▸ hz
  have part (u : ℝ) (hu : u ≤ a+c) (hb : ∀ s ∈ Icc a u, |(x s).1| ≤ R+1) :
      Driven w H N e t q x a u := by
    have hsub : Icc a u ⊆ Icc a (a+c) := Icc_subset_Icc_right hu
    refine ⟨hf.continuous.comp_continuousOn
      (continuousOn_id.prodMk (hc.mono hsub)),fun s hs' => ?_⟩
    have hh := hv s (hsub hs')
    simp only [G,trim_eq (hb s hs')] at hh
    exact hh
  refine ⟨x,hx,part _ le_rfl (confined hc hi ?_)⟩
  exact fun u hu hb => (h _ _ _ (part _ hu.2 hb) hu.1 hu.2 hi).trans_lt hd

end Stability.Pulses.Word
