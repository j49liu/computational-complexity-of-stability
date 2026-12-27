import Stability.Section09.Copies
import Stability.Section09.BlockMean

/-! # The forward limit set lies on the two copies and retains the label -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

section Compact
variable {X : Type} [MetricSpace X] [CompactSpace X] {ϕ : Flow ℝ X} {x y : X}

def Limit (ϕ : Flow ℝ X) (x y : X) :=
  ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun i => ϕ (s i) x) atTop (𝓝 y)

omit [CompactSpace X] in
theorem Limit.shift (h : Limit ϕ x y) (t : ℝ) : Limit ϕ x (ϕ t y) := by
  obtain ⟨s,hs,hv⟩ := h
  refine ⟨fun i => t + s i,tendsto_atTop_add_const_left _ _ hs,?_⟩
  simp only [ϕ.map_add]
  exact (ϕ.continuous continuous_const continuous_id).continuousAt.tendsto.comp hv

theorem some_limit (ϕ : Flow ℝ X) (x : X) : ∃ y, Limit ϕ x y := by
  obtain ⟨y,u,hu,h⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => ϕ n x)
  exact ⟨y,_,tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop,h⟩

theorem negative_near_limits {f : X → ℝ} (hf : Continuous f)
    (h : ∀ y, Limit ϕ x y → f y < 0) :
    ∀ᶠ t in atTop, f (ϕ t x) < 0 := by
  by_contra hh
  have hi (n : ℕ) := frequently_atTop.mp (not_eventually.mp hh) n
  choose s hs hn using hi
  obtain ⟨y,u,hu,ht⟩ := CompactSpace.tendsto_subseq (fun n => ϕ (s n) x)
  have htop := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hl := h y ⟨s ∘ u,htop.comp hu.tendsto_atTop,ht⟩
  exact hl.not_ge (ge_of_tendsto (hf.continuousAt.tendsto.comp ht)
    (Eventually.of_forall fun n => not_lt.mp (hn (u n))))

omit [CompactSpace X] in
theorem Limit.monotone {f : X → ℝ} (h : Limit ϕ x y) (hf : Continuous f)
    (hm : Monotone (fun t => f (ϕ t x))) (hb : ∀ t, f (ϕ t x) ≤ 1) (t : ℝ) :
    f (ϕ t y) = f y := by
  have hl := tendsto_atTop_ciSup hm ⟨1,by rintro _ ⟨s,rfl⟩; exact hb s⟩
  have he (z) (hz : Limit ϕ x z) : f z = ⨆ t, f (ϕ t x) := by
    obtain ⟨s,hs,ht⟩ := hz
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp ht) (hl.comp hs)
  exact (he _ (h.shift t)).trans (he _ h).symm

end Compact

namespace Angular.Rotor
variable {N H : ℕ} {A : Rotor N H} {e : ℕ}
    {ϕ : Flow ℝ (sphere N H)} {x y : sphere N H}

theorem limit_copy (hf : Generates ϕ (A.vector e)) (hw : 0 < weight x.val)
    (h : Limit ϕ x y) :
    (∀ t, Balanced (ϕ t y).val) ∧ label (chart y.val) = ratio x.val := by
  have hx := A.path_of_flow hf x
  have hy := A.path_of_flow hf y
  have hc : Continuous (fun z : sphere N H => weight z.val) :=
    weight_form.contDiff.continuous.comp continuous_subtype_val
  have hg : Continuous (fun z : sphere N H => tagged z.val) :=
    tagged_form.contDiff.continuous.comp continuous_subtype_val
  have he := h.monotone hc hx.increasing (fun t => weight_le (hx.unit t))
  obtain ⟨s,hs,ht⟩ := h
  have hm := hc.continuousAt.tendsto.comp ht
  have hp : 0 < weight y.val := by
    apply hw.trans_le
    refine ge_of_tendsto hm ?_
    filter_upwards [hs.eventually (eventually_ge_atTop 0)] with i hi
    simpa using hx.increasing hi
  have hb := hy.balance (by simpa using hp) (fun t => by simpa using he t)
  refine ⟨hb,?_⟩
  have hb' : Balanced y.val := by simpa using hb 0
  rw [← hb'.reads]
  have hq : tagged y.val = weight y.val * ratio x.val := by
    apply tendsto_nhds_unique (hg.continuousAt.tendsto.comp ht)
    apply (hm.mul_const (ratio x.val)).congr
    intro i
    simpa using (hx.aligned (s i)).symm
  rwa [hb'.one,one_mul] at hq

end Angular.Rotor

end Stability.Reward

