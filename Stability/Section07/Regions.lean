import Stability.Section07.SensorWindows

/-! Compact forbidden data for the second inspection, closed
forbidden data for the first one. The two margin hypotheses are
on the limiting sensor pairs at the designated sections. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Sensor

structure Regions (δ : ℝ) where
  N : Set U
  slab : Set U
  A : Set U
  B : Set U
  first : Set Joint
  second : Set Joint
  active : IsOpen N
  inner : IsOpen slab
  sectionA : IsClosed A
  sectionB : IsCompact B
  subset : B ⊆ slab
  exterior : ∃ L : ℝ, ∀ u : U, L < u 0 → u ∉ N ∧ u ∉ slab
  compact : IsCompact first
  closed : IsClosed second
  stay : ∀ x ∈ first, site x ∈ N
  index : ∀ x ∈ first, site x ∈ A → Z₃ x = 0 → indexWindow x
  radius : ∀ x ∈ second, site x ∈ B → Z₃ x = 0 → radiusWindow δ x

namespace Regions
variable {δ : ℝ} (R : Regions δ)

def reject := (site ⁻¹' R.Nᶜ) ∪
  ((site ⁻¹' R.A) ∩ {x | Z₃ x = 0} ∩ {x | indexWindow x}ᶜ)

def box := Icc (fun _ : Fin 3 => (-1 : ℝ)) (fun _ => 1)

def bad := (fun p : U × U => pair p.1 p.2) '' (R.B ×ˢ box) ∩
  ({x | Z₃ x = 0} ∩ {x | radiusWindow δ x}ᶜ)

def protectedPairs := R.second ∪ (site ⁻¹' R.slabᶜ)

theorem reject_closed : IsClosed R.reject :=
  (R.active.isClosed_compl.preimage site_cont).union
    (((R.sectionA.preimage site_cont).inter
      (isClosed_eq (continuous_apply _) continuous_const)).inter index_open.isClosed_compl)

theorem avoid : Disjoint R.first R.reject := by
  apply Set.disjoint_left.mpr
  rintro x hx (h|⟨⟨hA,h₀⟩,h⟩)
  · exact h (R.stay x hx)
  exact h (R.index x hx hA h₀)

theorem bad_compact : IsCompact R.bad := by
  have hc : Continuous fun p : U × U => pair p.1 p.2 := by
    apply continuous_pi
    rintro (i|i) <;> simp only [pair,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  exact ((R.sectionB.prod isCompact_Icc).image hc).inter_right
    ((isClosed_eq (continuous_apply _) continuous_const).inter (radius_open _).isClosed_compl)

theorem protected_closed : IsClosed R.protectedPairs :=
  R.closed.union (R.inner.isClosed_compl.preimage site_cont)

theorem protect : Disjoint R.bad R.protectedPairs := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨p,hp,rfl⟩,h₀,h⟩ (hx|hx)
  · exact h (R.radius _ hx hp.1 h₀)
  exact hx (R.subset hp.1)

def Pass (D Y : Polynomial) (S Ψ : Test) :=
  Signs D Y S Ψ ∧
  (∀ x ∈ R.first, 1 ≤ Separation.eval x S) ∧
  (∀ x ∈ R.second, 1 ≤ Separation.eval x Ψ) ∧
  (∀ (a : ℝ) (u : U), 0 ≤ test D Y S a u a → u ∈ R.N) ∧
  (∀ a u, u ∉ R.slab → ∀ s, 1 ≤ test D Y Ψ a u s) ∧
  (∀ a, 0 < a → ∀ u ∈ R.A, readAt a u Y = 0 → 0 ≤ test D Y S a u a →
    1/2 < readAt a u D / a ∧ readAt a u D / a < 2) ∧
  (∀ a, ∀ u ∈ R.B, readAt a u Y = 0 → ∀ s, 0 < s → 0 ≤ test D Y Ψ a u s →
    0 < readAt a u D ∧ |s / readAt a u D - 1| < 3*δ/4)


theorem polynomial_tests (D Y : Polynomial) : ∃ S Ψ, R.Pass D Y S Ψ := by
  obtain ⟨L,hL⟩ := R.exterior
  obtain ⟨S,Ψ,h,h₁,h₂,h₃,h₄⟩ := tests D Y _ _ _ _ R.compact R.reject_closed R.avoid
    R.bad_compact R.protected_closed R.protect L (fun _ _ u hu =>
      ⟨Or.inl (hL u hu).1,Or.inr (hL u hu).2⟩)
  refine ⟨S,Ψ,h,h₁,fun x hx => h₄ x (Or.inl hx),?_,
    fun a u hu s => h₄ _ (Or.inr hu),?_,?_⟩
  · intro a u ht
    by_contra hn
    exact (not_le.mpr ((h₂ (pair u (sensor D Y a u a)) (Or.inl hn)).trans_lt
      (by norm_num : (-1:ℝ) < 0))) ht
  · intro a ha u hu hy ht
    apply (index_iff u ha _ (readAt a u Y)).mp
    by_contra hn
    exact (not_le.mpr ((h₂ (pair u (sensor D Y a u a))
      (Or.inr ⟨⟨hu,by simp [Z₃,pair,sensor,Z,hy]⟩,hn⟩)).trans_lt (by norm_num : (-1:ℝ) < 0))) ht
  intro a u hu hy s hs ht
  apply (radius_iff u hs _ (readAt a u Y) δ).mp
  by_contra hn
  have hbad : pair u (sensor D Y a u s) ∈ R.bad :=
    ⟨⟨(u,sensor D Y a u s),⟨hu,cube hs _ _⟩,rfl⟩,by simp [Z₃,pair,sensor,Z,hy],hn⟩
  exact (not_le.mpr ((h₃ _ hbad).trans_lt (by norm_num : (-1:ℝ) < 0))) ht

end Regions
end Sensor
end Stability.Radial.Lift
