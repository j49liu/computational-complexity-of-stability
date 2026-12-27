import Stability.Section06.PeriodSegmentOrientation

/-! # Compatibility of the prescribed transfer on closed tubes

At either end of a passage the reference is constant. In the coordinates
of the incident site the completed response on an incoming edge is the
initial response on every outgoing edge. This identifies the germs on
overlaps, including those at the boundary of a port. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open Tube.Motion Filter Topology

namespace WireEmbedding
variable {I A : Type} {b m : ℕ} {η x y : ℝ} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b}

def transfer (s : Pull.System x y) (m : ℕ) (e : Move b) (u : Box) : Z × ℝ × ℝ :=
  ((early s (loops m e) u).1, (early s (loops m e) u).2 u.2)

def siteValue (l : p.Q ↪ ℕ) (s : Pull.System x y) (i : p.Q) (q : U) : Z × ℝ × ℝ :=
  (basepoint x y, respond s.actions ![q 0 - (l i:ℝ), q 1])

theorem siteValue_horizontal (l : p.Q ↪ ℕ) (s : Pull.System x y) (i : p.Q) (a : E) (t : ℝ) :
    siteValue l s i (horizontal (siteCenter l i a) t) =
      (basepoint x y, respond s.actions a) := by
  have he : ![(l i:ℝ) + a 0 - (l i:ℝ), a 1] = a := by
    funext k
    fin_cases k <;> simp
  exact congrArg (fun u => (basepoint x y, respond s.actions u)) he

variable (v : WireEmbedding p f (rho^m) η) (h : Width b (rho^m) η) (s : Pull.System x y)
  {j k : WireEdge p} {z w : Box}

theorem start_germ (hz : z.1 ≤ 1/112) (j : WireEdge p) :
    ∀ᶠ u in 𝓝 z, siteValue v.label s j.src (v.embed j u) =
      transfer s m ((wireGraph p f).action j) u := by
  have ht : z.1 < 1/64 := by linarith
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds ht)] with u hu
  change u.1 < 1/64 at hu
  have he := v.start j u.1 (by linarith) u.2
  rw [Prod.mk.eta] at he
  rw [he,siteValue_horizontal,transfer,early,word_start s _ (by linarith : 16*u.1 ≤ 1/4)]
  rfl

theorem finish_germ (hz : 1-1/112 ≤ z.1) (j : WireEdge p) :
    ∀ᶠ u in 𝓝 z, siteValue v.label s j.dst (v.embed j u) =
      transfer s m ((wireGraph p f).action j) u := by
  have ht : 55/56 < z.1 := by linarith
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ht)] with u hu
  change 55/56 < u.1 at hu
  have he := v.finish j u.1 hu.le u.2
  rw [Prod.mk.eta] at he
  rw [he,siteValue_horizontal,transfer,early,word_finish s _ (by linarith : 3/4 ≤ 16*u.1)]
  exact Prod.ext rfl (after_stack s m ((wireGraph p f).action j) u.2).symm

include h in
theorem interior_or_site
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j))) :
    z ∈ Ioo (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)) ∨
      ∃ (i : p.Q) (a : E) (e : Move b), a ∈ closure (port (rho^m) η e) ∧
        v.embed j z = horizontal (siteCenter v.label i a) 0 ∧
        ∀ᶠ u in 𝓝 z, siteValue v.label s i (v.embed j u) =
          transfer s m ((wireGraph p f).action j) u := by
  rcases hz.1.1.eq_or_lt with h₀ | h₀
  · refine Or.inr ⟨j.src,z.2,_,hz.2,?_,v.start_germ s (z := z) (by linarith) j⟩
    simpa only [show 14*z.1 = 0 by rw [← h₀,mul_zero]] using
      v.start j z.1 (by linarith) z.2
  rcases hz.1.2.eq_or_lt with h₁ | h₁
  · refine Or.inr ⟨j.dst,_,_,h.arrival_mem hz.2,?_,v.finish_germ s (z := z) (by linarith) j⟩
    simpa only [show 14*(z.1-1) = 0 by rw [h₁,sub_self,mul_zero]] using
      v.finish j z.1 (by linarith) z.2
  exact Or.inl ⟨⟨h₀,h₁⟩,hz.2⟩

theorem local_transfer
    (hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j))) :
    ∃ F : U → Z × ℝ × ℝ, ∀ᶠ u in 𝓝 z,
      F (v.embed j u) = transfer s m ((wireGraph p f).action j) u := by
  obtain ⟨A,hA⟩ := v.regular j z hz
  have hd : HasStrictFDerivAt (v.embed j) (A : Box →L[ℝ] U) z := by
    rw [hA]
    exact (v.smooth j z hz).hasStrictFDerivAt (by simp)
  let g := hd.localInverse (v.embed j) A z
  exact ⟨transfer s m ((wireGraph p f).action j) ∘ g,
    hd.eventually_left_inverse.mono fun _ hu => congrArg (transfer s m _) hu⟩

theorem transfer_unique {F G : U → Z × ℝ × ℝ}
    (hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j)))
    (hF : ∀ᶠ u in 𝓝 z, F (v.embed j u) = transfer s m ((wireGraph p f).action j) u)
    (hG : ∀ᶠ u in 𝓝 z, G (v.embed j u) = transfer s m ((wireGraph p f).action j) u) :
    F =ᶠ[𝓝 (v.embed j z)] G := by
  obtain ⟨A,hA⟩ := v.regular j z hz
  have hd : HasStrictFDerivAt (v.embed j) (A : Box →L[ℝ] U) z := by
    rw [hA]
    exact (v.smooth j z hz).hasStrictFDerivAt (by simp)
  rw [← hd.map_nhds_eq_of_equiv,EventuallyEq,eventually_map]
  exact (hF.and hG).mono fun _ hu => hu.1.trans hu.2.symm

include h

theorem coincidence_germ
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)))
    (hw : w ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action k)))
    (he : v.embed j z = v.embed k w) :
    ∃ F : U → Z × ℝ × ℝ,
      (∀ᶠ u in 𝓝 z, F (v.embed j u) = transfer s m ((wireGraph p f).action j) u) ∧
      (∀ᶠ u in 𝓝 w, F (v.embed k u) = transfer s m ((wireGraph p f).action k) u) := by
  have hs {a : E} {e : Move b} (ha : a ∈ closure (port (rho^m) η e)) : a ∈ square η :=
    mem_ball_zero_iff.mpr (by linarith [closed_port_bound ha, h.positive])
  rcases v.interior_or_site h s hz with hz' | ⟨i,a,e,ha,hi,hi'⟩ <;>
    rcases v.interior_or_site h s hw with hw' | ⟨i',a',e',ha',hi₂,hi₂'⟩
  · obtain ⟨rfl,rfl⟩ := v.unique j k z hz' w hw' he
    obtain ⟨F,hF⟩ := v.local_transfer s hz.2
    exact ⟨F,hF,hF⟩
  · exact (v.clear i' j z hz' a' (hs ha') (he.trans hi₂).symm).elim
  · exact (v.clear i k w hw' a (hs ha) (hi.symm.trans he)).elim
  · have eq := Connections.horizontal_injective (hi.symm.trans (he.trans hi₂))
    obtain ⟨rfl,_⟩ := h.closed_center_inj v.label ha ha' eq
    exact ⟨siteValue v.label s i,hi',hi₂'⟩

theorem coincidence_ambient {F G : U → Z × ℝ × ℝ}
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)))
    (hw : w ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action k)))
    (he : v.embed j z = v.embed k w)
    (hF : ∀ᶠ u in 𝓝 z, F (v.embed j u) = transfer s m ((wireGraph p f).action j) u)
    (hG : ∀ᶠ u in 𝓝 w, G (v.embed k u) = transfer s m ((wireGraph p f).action k) u) :
    F =ᶠ[𝓝 (v.embed j z)] G := by
  obtain ⟨H,hj,hk⟩ := v.coincidence_germ h s hz hw he
  apply (v.transfer_unique s hz.2 hF hj).trans
  rw [he]
  exact v.transfer_unique s hw.2 hk hG

theorem coincidence
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)))
    (hw : w ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action k)))
    (he : v.embed j z = v.embed k w) :
    (early s (loops m ((wireGraph p f).action j)) z).1 =
      (early s (loops m ((wireGraph p f).action k)) w).1 ∧
    (early s (loops m ((wireGraph p f).action j)) z).2 z.2 =
      (early s (loops m ((wireGraph p f).action k)) w).2 w.2 := by
  obtain ⟨F,hj,hk⟩ := v.coincidence_germ h s hz hw he
  exact Prod.mk.inj (hj.self_of_nhds.symm.trans ((congrArg F he).trans hk.self_of_nhds))

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
