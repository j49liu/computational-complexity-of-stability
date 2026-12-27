import Stability.Section06.PeriodColor

/-! Smooth defining functions obtained from choices of sides. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S : Set (Point ι)} {f b : Point ι → ℝ}

structure Marker (S : Set (Point ι)) (f b a : Point ι → ℝ) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 a x
  small : ∀ x ∈ S, |a x| ≤ 1/2
  zero : ∀ x ∈ S, a x = 0 ↔ f x = 0 ∧ 0 < b x
  unit : ∀ x ∈ S, a x = 0 → ∃ u : ℝ, u ≠ 0 ∧ ∀ᶠ w in 𝓝 x, f w = a w * u

theorem marker (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x) (hn : ∀ x ∈ S, f x = 0 → b x ≠ 0)
    {s : Point ι → ℝ} (h : Side S f b s) :
    ∃ a, Marker S f b a := by
  let a (x : Point ι) := s x * size (f x) (b x)
  have onCut (x) (hx : x ∈ S) (hz : f x = 0) (hy : 0 < b x) :
      ∃ u : ℝ, u ≠ 0 ∧ ∀ᶠ w in 𝓝 x, a w = u*f w := by
    obtain ⟨u,hu,_,he⟩ := h.on _ hx hz hy
    refine ⟨u,hu,?_⟩
    filter_upwards [he,select_on (hf _ hx) (hb _ hx) hz hy] with w hw hw'
    simp only [a,hw',hw]
  have zero (x) (hx : x ∈ S) : a x = 0 ↔ f x = 0 ∧ 0 < b x := by
    by_cases hz : f x = 0
    · rcases lt_or_gt_of_ne (hn _ hx hz) with hy|hy
      · have hs := (h.off _ hx (.inr hy)).1
        have hh := (select_off (hf _ hx) (hb _ hx) hz hy).self_of_nhds
        have hn : s x ≠ 0 := by intro he; simp [he] at hs
        simp [a,hh,hn,hy.not_gt]
      obtain ⟨u,_,hu⟩ := onCut _ hx hz hy
      simp [hu.self_of_nhds,hz,hy]
    have hs := (h.off _ hx (.inl hz)).1
    have hn : s x ≠ 0 := by intro he; simp [he] at hs
    simp [a,hn,hz,(size_pos hz (b x)).ne']
  refine ⟨a,?_,?_,zero,?_⟩
  · intro x hx
    by_cases hz : f x = 0
    · rcases lt_or_gt_of_ne (hn _ hx hz) with hy|hy
      · apply (contDiffAt_const (c := s x * (1/2))).congr_of_eventuallyEq
        filter_upwards [(h.off _ hx (.inr hy)).2,select_off (hf _ hx) (hb _ hx) hz hy]
          with w hw hw'
        simp [a,hw,hw']
      obtain ⟨u,_,hu⟩ := onCut _ hx hz hy
      exact (contDiffAt_const.mul (hf _ hx)).congr_of_eventuallyEq hu
    apply ((contDiffAt_const (c := s x)).mul
      (size_smooth (hf _ hx) (hb _ hx) hz)).congr_of_eventuallyEq
    filter_upwards [(h.off _ hx (.inl hz)).2] with w hw
    simp [a,hw]
  · intro x hx
    by_cases hz : a x = 0
    · simp [hz]
    have hh : f x ≠ 0 ∨ b x < 0 := by
      by_cases h₁ : f x = 0
      · exact .inr ((lt_or_gt_of_ne (hn _ hx h₁)).resolve_right
          fun h₂ => hz ((zero x hx).mpr ⟨h₁,h₂⟩))
      exact .inl h₁
    unfold a
    rw [abs_mul,(h.off _ hx hh).1,one_mul,
      abs_of_nonneg (size_bound _ _).1]
    exact (size_bound _ _).2
  intro x hx hz
  obtain ⟨h₁,h₂⟩ := (zero x hx).mp hz
  obtain ⟨u,hu,he⟩ := onCut x hx h₁ h₂
  refine ⟨u⁻¹,inv_ne_zero hu,?_⟩
  filter_upwards [he] with w hw
  rw [hw]
  field_simp

end Stability.Period.Routing
