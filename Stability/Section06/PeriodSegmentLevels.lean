import Mathlib

/-! # Parity of the selected crossings of a doubled path

The zero set is compact and every zero is isolated. Restricting it
by an arbitrary positive test therefore gives a finite set. The half
period pairs the selected points of the two half-open intervals. -/
namespace Stability.Period.Routing.Chart.Segment
open Set Filter Topology

theorem doubled_levels {F B : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 1)) (h₀ : F 0 ≠ 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, F t = 0 → ∃ d, d ≠ 0 ∧ HasDerivAt F d t)
    (hp : ∀ t ∈ Icc (0:ℝ) (1/2), F (t+1/2) = F t ∧ B (t+1/2) = B t) :
    ∃ L : Finset ℝ, Even L.card ∧ ∀ t, t ∈ L ↔ t ∈ Icc (0:ℝ) 1 ∧ F t = 0 ∧ 0 < B t := by
  let Z := Icc (0:ℝ) 1 ∩ F ⁻¹' {0}
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hz : IsDiscrete Z := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro t ht
    obtain ⟨d,hn,hd'⟩ := hd t ht.1 ht.2
    rw [inf_principal_eq_bot]
    filter_upwards [hd'.eventually_ne (c:=0) hn] with s hs
    exact fun h => hs h.2
  have hf : {t : ℝ | t ∈ Ioc (0:ℝ) (1/2) ∧ F t = 0 ∧ 0 < B t}.Finite := by
    apply (hk.finite hz).subset
    rintro t ⟨⟨ht,ht'⟩,he,_⟩
    exact ⟨⟨ht.le,by linarith⟩,he⟩
  let H := hf.toFinset
  have mem (t : ℝ) : t ∈ H ↔ t ∈ Ioc (0:ℝ) (1/2) ∧ F t = 0 ∧ 0 < B t :=
    hf.mem_toFinset
  have disjoint : Disjoint H (H.image (fun t => t+1/2)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    linarith [((mem _).mp ht).1.2,((mem _).mp hs).1.1]
  refine ⟨H ∪ H.image (fun t => t+1/2),?_,fun t => ?_⟩
  · rw [Finset.card_union_of_disjoint disjoint,
      Finset.card_image_of_injective _ (add_left_injective _)]
    exact ⟨H.card,rfl⟩
  rw [Finset.mem_union,Finset.mem_image,mem]
  constructor
  · rintro (⟨⟨ht,ht'⟩,he,hb⟩|⟨s,hs,rfl⟩)
    · exact ⟨⟨ht.le,by linarith⟩,he,hb⟩
    obtain ⟨⟨hl,hr⟩,he,hb⟩ := (mem s).mp hs
    obtain ⟨hF,hB⟩ := hp s ⟨hl.le,hr⟩
    rw [hF,hB]
    exact ⟨⟨by linarith,by linarith⟩,he,hb⟩
  rintro ⟨⟨hl,hr⟩,he,hb⟩
  rcases le_or_gt t (1/2) with ht|ht
  · exact Or.inl ⟨⟨hl.lt_of_ne (fun h => h₀ (h.symm ▸ he)),ht⟩,he,hb⟩
  refine Or.inr ⟨t-1/2,(mem _).mpr ?_,sub_add_cancel _ _⟩
  obtain ⟨hF,hB⟩ := hp (t-1/2) ⟨by linarith,by linarith⟩
  rw [sub_add_cancel] at hF hB
  exact ⟨⟨by linarith,by linarith⟩,hF.symm.trans he,hB ▸ hb⟩

end Stability.Period.Routing.Chart.Segment
