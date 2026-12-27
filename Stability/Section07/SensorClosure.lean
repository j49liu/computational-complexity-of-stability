import Stability.Section07.SensorTrack

/-! The protected sets for both polynomial tests are closures of
readings on complete curves. No uniform lower bound for the input
scale or the radius is imposed. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Sensor
open Metric
variable {G : U → U} {D Y : U → ℝ} {K A : Set U} {δ q : ℝ} {v : ℝ → U}

def samples (G : U → U) (D Y : U → ℝ) (K A : Set U) (δ : ℝ) :=
  {z : Joint | ∃ (v : ℝ → U) (t q b : ℝ), Path G K v ∧ 0 < q ∧ 0 < b ∧
    TrueAt A D v q δ ∧ |b/q-1| ≤ δ/2 ∧ z = pair (v t) (Z b (D (v t)) (Y (v t)))}

def protectedSet (G : U → U) (D Y : U → ℝ) (K A : Set U) (δ : ℝ) :=
  closure (samples G D Y K A δ)

theorem protected_mem (hv : Path G K v) (hr : TrueAt A D v q δ) (hq : 0 < q)
    {b : ℝ} (hb : 0 < b) (h : |b/q-1| ≤ δ/2) (t : ℝ) :
    pair (v t) (Z b (D (v t)) (Y (v t))) ∈ protectedSet G D Y K A δ :=
  subset_closure ⟨v,t,q,b,hv,hq,hb,hr,h,rfl⟩

theorem protected_compact (hk : IsCompact K) : IsCompact (protectedSet G D Y K A δ) := by
  have hc : Continuous fun p : U × U => pair p.1 p.2 := by
    apply continuous_pi
    rintro (i|i) <;> simp only [pair,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have h : IsCompact ((fun p : U × U => pair p.1 p.2) '' (K ×ˢ Regions.box)) :=
    (hk.prod isCompact_Icc).image hc
  apply h.of_isClosed_subset isClosed_closure
  apply h.isClosed.closure_subset_iff.mpr
  rintro _ ⟨v,t,q,b,hv,_,hb,_,_,rfl⟩
  exact ⟨(v t,Z b (D (v t)) (Y (v t))),⟨hv.live t,cube hb _ _⟩,rfl⟩

theorem protected_live (hk : IsCompact K) {x : Joint}
    (hx : x ∈ protectedSet G D Y K A δ) : site x ∈ K := by
  apply (hk.isClosed.preimage site_cont).closure_subset_iff.mpr _ hx
  rintro _ ⟨v,t,q,b,hv,_,_,_,_,rfl⟩
  exact hv.live t

theorem protected_core (h : Middle G Y K A) (hk : IsCompact K) (hg : Continuous G)
    (hd : ContDiff ℝ 1 D) (hy : ContDiff ℝ 1 Y) (hp : 0 < δ) (hs : δ < 1/100)
    {x : Joint} (hx : x ∈ protectedSet G D Y K A δ) (ha : site x ∈ A) (hj : Z₃ x = 0) :
    Core δ x := by
  obtain ⟨M,hM⟩ := h.near hk hg hd hy (protected_live hk hx) ha δ
  have hz : Continuous Z₃ := continuous_apply _
  have hj' : Z₃ x < threshold δ M := hj.trans_lt (threshold_pos hp _)
  have hf := (mem_closure_iff_frequently.mp hx).and_eventually
    ((site_cont.continuousAt.eventually hM).and (hz.continuousAt.eventually (gt_mem_nhds hj')))
  apply (core_closed δ).mem_of_frequently_of_tendsto _ tendsto_id
  apply hf.mono
  rintro _ ⟨⟨v,t,q,b,hv,hq,hb,hr,hi,rfl⟩,hD,hj'⟩
  exact core hb hq hp hs hi (hD v t q rfl hv hq hr) hj'

end Sensor
end Stability.Radial.Lift
