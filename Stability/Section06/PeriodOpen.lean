import Stability.Section06.PeriodPlane

/-! # Open constraints and a common rational representation

A compact image in an open target admits a uniform error tolerance.
Continuity of the approximating tuple then extends target membership
to an open neighborhood. A finite product clears all denominators
on another open neighborhood of the same compact set. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology

def Surface := {p : Point Output | 0 < (p .base)^2 + (p .angle)^4}

theorem surface_open : IsOpen Surface :=
  isOpen_lt continuous_const (((continuous_apply Output.base).pow 2).add
    ((continuous_apply Output.angle).pow 4))

variable {ι : Type} {K : Set (Point ι)}

theorem near_target [Fintype ι] (hk : IsCompact K) {p : Point ι → Point Output}
    (hc : ∀ x ∈ K, ContinuousAt p x) {U : Set (Point Output)} (ho : IsOpen U)
    (hu : ∀ x ∈ K, p x ∈ U) :
    ∃ ε > 0, ∀ q : Point ι → Point Output, (∀ i, Regular K (fun x => q x i)) →
      Close K ε p q → ∃ V : Set (Point ι), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, q x ∈ U := by
  have hpk := hk.image_of_continuousOn (show ContinuousOn p K from fun x hx =>
    (hc x hx).continuousWithinAt)
  have hU : ∀ z ∈ p '' K, ∀ᶠ y in 𝓝 z, y ∈ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact ho.eventually_mem (hu x hx)
  obtain ⟨ε,he,ht⟩ := compact_transfer (g := id) hpk hU (fun _ _ => continuousAt_id)
    (show (0:ℝ) < 1 by norm_num)
  refine ⟨ε,he,fun q hq h => ⟨interior (q ⁻¹' U),isOpen_interior,?_,
    fun x hx => show x ∈ q ⁻¹' U from interior_subset hx⟩⟩
  intro x hx
  have hd := h x hx
  rw [jet,jet,Prod.dist_eq,max_lt_iff] at hd
  have hu' := (ht (p x) ⟨x,hx,rfl⟩ (q x) hd.1).1
  have hcont : ContinuousAt q x :=
    continuousAt_pi.mpr (fun i => ((hq i).smooth hx).continuousAt)
  exact mem_interior_iff_mem_nhds.mpr (hcont (ho.mem_nhds hu'))

theorem common_denominator {β : Type} [Fintype β] {q : Point ι → Point β}
    (hq : ∀ i, Regular K (fun x => q x i)) :
    ∃ (D : MvPolynomial ι ℚ) (P : β → MvPolynomial ι ℚ) (V : Set (Point ι)),
      IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, read D x ≠ 0 ∧ ∀ i, q x i * read D x = read (P i) x := by
  classical
  unfold Regular at hq
  choose p d h using hq
  let D := ∏ i, d i
  let P (i : β) := p i * ∏ j ∈ Finset.univ.erase i, d j
  let W := {x : Point ι | ∀ i, read (d i) x ≠ 0 ∧ q x i * read (d i) x = read (p i) x}
  refine ⟨D,P,interior W,isOpen_interior,?_,?_⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact eventually_all.mpr fun i => h i x hx
  intro x hx
  have hW : x ∈ W := interior_subset hx
  constructor
  · unfold D read
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hW i).1
  intro i
  have hd : D = d i * ∏ j ∈ Finset.univ.erase i, d j :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [hd]
  have hi := (hW i).2
  unfold read at hi ⊢
  unfold P
  rw [map_mul,← mul_assoc,hi,map_mul]

end Stability.Period.Routing
