import Stability.Section07.UnsignedTrace

/-! Arbitrary real starts can give a finite initial fragment. Once
all cuts have been reached the forward graph gives fixed labels,
even if the signed clock has reversed between some cuts. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Probe.Site
open Sensor Transport
variable {K : ℝ} {Z : Site K} {e i : ℕ} {x y : ℝ} {u v : ℝ → U} {d σ φ θ : ℝ → ℝ}

theorem cut_unique {b : ℝ} (hx : Cut φ b x) (hy : Cut φ b y) : x = y :=
  le_antisymm (hx.2.2 y hy.1 hy.2.1.ge) (hy.2.2 x hx.1 hx.2.1.ge)

theorem Trace.labels (H : Z.Trace e u σ d φ v θ) (hg : Z.ForwardGraph) (i : ℕ) :
    ∃ j n, ∀ x y, Cut φ (Z.mark i) x → Cut φ (Z.mark (i+1)) y →
      Z.passage e j n u σ x y := by
  by_cases h : ∃ x y, Cut φ (Z.mark i) x ∧ Cut φ (Z.mark (i+1)) y
  · obtain ⟨x,y,hx,hy⟩ := h
    obtain ⟨j,n,hjn⟩ := hg.single _ _ _ _ (H.epoch hx hy)
    refine ⟨j,n,fun a b ha hb => ?_⟩
    rw [cut_unique ha hx,cut_unique hb hy]
    exact H.passage hx hy hjn
  exact ⟨0,0,fun x y hx hy => (h ⟨x,y,hx,hy⟩).elim⟩

theorem Trace.run (H : Z.Trace e u σ d φ v θ) (hg : Z.ForwardGraph) :
    Z.run e u σ φ := by
  by_cases h : ∀ i, ∃ t, Cut φ (Z.mark i) t
  · choose t ht using h
    obtain ⟨j,n,hn,hd⟩ := hg.infinite e v (σ ∘ t) (H.unbounded ht)
      (fun i => H.epoch (ht i) (ht (i+1)))
    refine ⟨fun _ => j,fun _ => n,?_,fun _ j₀ n₀ hh => ?_⟩
    · intro i x y hx hy
      rw [← Z.mark_next] at hy
      rw [cut_unique hx (ht i),cut_unique hy (ht (i+1))]
      exact H.passage (ht i) (ht _) (hd i)
    obtain ⟨_,rfl,rfl⟩ := hh.exists
    exact hn
  choose j n hj using H.labels hg
  exact ⟨j,n,fun i x y hx hy => hj i x y hx (by rw [Z.mark_next]; exact hy),
    fun hall => (h hall).elim⟩

theorem ForwardGraph.decode (hg : Z.ForwardGraph) : Z.Decode := by
  intro e u σ d φ hu hσ hd hφ h₀ hi hs hn _ hv hf ha hp
  have h : Z.Traversal e u σ d φ := ⟨hu,hσ,hd,hφ,h₀,hi,hs,hn,hv,hf,ha,hp⟩
  obtain ⟨_,_,H⟩ := h.trace hg.bounded
  exact H.run hg

end Probe.Site
end Stability.Radial.Lift
