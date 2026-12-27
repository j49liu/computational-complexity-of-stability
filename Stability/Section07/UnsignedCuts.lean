import Stability.Section07.UnsignedFlow

/-! A positive crossing of a first-hit level transports to a positive
first hit on the unweighted path, even if the signed clock has gone
below zero. Consecutive cuts have strictly ordered clock values. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Transport
variable {σ φ θ : ℝ → ℝ} {x y b w : ℝ}

theorem earlier {d : ℝ} (hd : HasDerivAt σ d x) (hp : 0 < d) {a : ℝ} (ha : a < x) :
    ∃ u ∈ Ioo a x, σ u < σ x := by
  have he : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 < t⁻¹ * (σ (x+t) - σ x) :=
    hd.tendsto_slope_zero_left.eventually (lt_mem_nhds hp)
  obtain ⟨t,⟨ht,hh⟩,hi⟩ :=
    ((eventually_mem_nhdsWithin.and he).and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (sub_neg.mpr ha)))).exists
  have ht' : t < 0 := ht
  refine ⟨x+t,⟨by linarith,by linarith⟩,?_⟩
  by_contra! h
  exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht'.le) (sub_nonneg.mpr h))

theorem cut_image (hc : ContinuousOn σ (Ici 0)) (hz : σ 0 = 0)
    (he : EqOn φ (θ ∘ σ) (Ici 0)) (hx : Cut φ b x) (hi : φ 0 < b)
    {d : ℝ} (hd : HasDerivAt σ d x) (hp : 0 < d) :
    0 < σ x ∧ Cut θ b (σ x) := by
  have h₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hi.ne hx.2.1)
  have hb : θ (σ x) = b := (he hx.1).symm.trans hx.2.1
  have hpos : 0 < σ x := by
    by_contra! h
    obtain ⟨u,hu,hlt⟩ := earlier hd hp h₀
    obtain ⟨v,hv,he'⟩ := intermediate_value_Icc' hu.1.le (hc.mono Icc_subset_Ici_self)
      (show σ x ∈ Icc (σ u) (σ 0) from ⟨hlt.le,h.trans_eq hz.symm⟩)
    have hφ : φ v = b := (he hv.1).trans ((congrArg θ he').trans hb)
    exact hu.2.not_ge ((hx.2.2 _ hv.1 hφ.ge).trans hv.2)
  refine ⟨hpos,hpos.le,hb,fun u hu hθ => ?_⟩
  by_contra! hlt
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hx.1 (hc.mono Icc_subset_Ici_self)
    (show u ∈ Icc (σ 0) (σ x) from ⟨hz.trans_le hu,hlt.le⟩)
  have hφ : b ≤ φ v := hθ.trans_eq ((congrArg θ hv').symm.trans (he hv.1).symm)
  exact hlt.ne (hv'.symm.trans (congrArg σ (le_antisymm hv.2 (hx.2.2 _ hv.1 hφ))))

theorem between_cuts {d : ℝ → ℝ} (hc : ContinuousOn φ (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt φ (d t) t)
    (hp : ∀ t, 0 < t → φ t = b → 0 < d t)
    (hx : Cut φ b x) (hi : φ 0 < b) {c t : ℝ} (hy : Cut φ c y) (ht : t ∈ Ioo x y) :
    φ t ∈ Ioo b c := by
  have ht' := hx.1.trans_lt ht.1
  have hl := no_reverse hc hd hi.ne hp hx.1 hx.2.1.ge ht.1.le
  refine ⟨lt_of_le_of_ne hl ?_,lt_of_not_ge fun h => ht.2.not_ge (hy.2.2 t ht'.le h)⟩
  intro he
  obtain ⟨s,hs,hlt⟩ := earlier (hd t ht') (hp t ht' he.symm) ht.1
  exact hlt.not_ge (he.ge.trans (no_reverse hc hd hi.ne hp hx.1 hx.2.1.ge hs.1.le))

end Transport
end Stability.Radial.Lift
