import Stability.Section06.PeriodPlane

/-! # Division along separated cuts

Local smooth quotients agree on overlaps since they agree away from the
zero set of the numerator. Regular zero sets can be avoided simultaneously
by shrinking neighborhoods successively. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology
variable {ι : Type} [Fintype ι]

theorem glue_quotients (S : Set (Point ι)) (hs : IsOpen S) (f d : Point ι → ℝ)
    (hd : S ⊆ closure {x ∈ S | f x ≠ 0})
    (hl : ∀ x ∈ S, ∃ g : Point ι → ℝ, ContDiffAt ℝ 1 g x ∧ g x ≠ 0 ∧
      ∀ᶠ w in 𝓝 x, f w = d w * g w) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      (∀ x ∈ S, f x = d x * g x) ∧ ∀ x ∈ S, g x ≠ 0 := by
  choose! G hG hn he using hl
  refine ⟨fun x => G x x,?_,fun x hx => (he x hx).self_of_nhds,hn⟩
  intro x hx
  apply (hG x hx).congr_of_eventuallyEq
  filter_upwards [hs.eventually_mem hx, (hG x hx).eventually (by simp),
    (he x hx).eventually_nhds] with y hy hc he'
  let Z := {w ∈ S | f w ≠ 0}
  have : (𝓝[Z] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd hy)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hG y hy).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Z)))
    hc.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, (he y hy).filter_mono nhdsWithin_le_nhds,
    he'.filter_mono nhdsWithin_le_nhds] with w hw hw₁ hw₂
  have hdw : d w ≠ 0 := fun hz => hw.2 (hw₁.trans (by rw [hz,zero_mul]))
  exact mul_left_cancel₀ hdw (hw₁.symm.trans hw₂)

theorem divide_pair (S : Set (Point ι)) (hs : IsOpen S) (f a b : Point ι → ℝ)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) (ha : ∀ x ∈ S, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x) (hd : S ⊆ closure {x ∈ S | f x ≠ 0})
    (hz : ∀ x ∈ S, f x = 0 ↔ a x * b x = 0) (hsep : ∀ x ∈ S, Sep (a x) (b x))
    (h₁ : ∀ x ∈ S, a x = 0 → ∃ u : ℝ, u ≠ 0 ∧ ∀ᶠ w in 𝓝 x, f w = a w * u)
    (h₂ : ∀ x ∈ S, b x = 0 → ∃ u : ℝ, u ≠ 0 ∧ ∀ᶠ w in 𝓝 x, f w = b w * u) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      (∀ x ∈ S, f x = a x * b x * g x) ∧ ∀ x ∈ S, g x ≠ 0 := by
  apply glue_quotients S hs f (fun x => a x * b x) hd
  intro x hx
  by_cases h : a x = 0
  · have h' : b x ≠ 0 := by
      intro h'
      simpa [Sep,h,h'] using hsep x hx
    obtain ⟨u,hu,he⟩ := h₁ x hx h
    refine ⟨fun w => u / b w,contDiffAt_const.div (hb x hx) h',div_ne_zero hu h',?_⟩
    filter_upwards [he,(hb x hx).continuousAt.eventually_ne h'] with w hw hn
    rw [hw,mul_assoc,mul_div_cancel₀ _ hn]
  by_cases h' : b x = 0
  · obtain ⟨u,hu,he⟩ := h₂ x hx h'
    refine ⟨fun w => u / a w,contDiffAt_const.div (ha x hx) h,div_ne_zero hu h,?_⟩
    filter_upwards [he,(ha x hx).continuousAt.eventually_ne h] with w hw hn
    rw [hw,mul_comm (a w),mul_assoc,mul_div_cancel₀ _ hn]
  have hne := mul_ne_zero h h'
  have hc := (ha x hx).mul (hb x hx)
  refine ⟨fun w => f w / (a w * b w),(hf x hx).div hc hne,
    div_ne_zero (mt (hz x hx).mp hne) hne,?_⟩
  filter_upwards [hc.continuousAt.eventually_ne hne] with w hw
  exact (mul_div_cancel₀ _ hw).symm

omit [Fintype ι] in
/-- Every neighborhood of a regular zero contains a nonzero value. -/
theorem regular_dense (S : Set (Point ι)) (hs : IsOpen S) (f : Point ι → ℝ)
    (h : ∀ x ∈ S, f x = 0 → fderiv ℝ f x ≠ 0) :
    S ⊆ closure {x ∈ S | f x ≠ 0} := by
  intro x hx
  apply mem_closure_iff_frequently.mpr
  intro hn
  have he : f =ᶠ[𝓝 x] Function.const _ (0 : ℝ) := by
    filter_upwards [hn,hs.eventually_mem hx] with y hy hy'
    exact not_ne_iff.mp fun hn' => hy ⟨hy',hn'⟩
  apply h x hx he.self_of_nhds
  rw [he.fderiv_eq,fderiv_const]
  rfl

omit [Fintype ι] in
theorem off_dense (S : Set (Point ι)) (p : Point ι → Point Output) (hs : IsOpen S)
    (hc : ∀ x ∈ S, ContinuousAt p x)
    (h₁ : ∀ x ∈ S, p x .radius₁ = 0 → fderiv ℝ (fun x => p x .radius₁) x ≠ 0)
    (h₂ : ∀ x ∈ S, p x .radius₂ = 0 → fderiv ℝ (fun x => p x .radius₂) x ≠ 0)
    (h₃ : ∀ x ∈ S, Factors.split (p x) = 0 →
      fderiv ℝ (fun x => Factors.split (p x)) x ≠ 0) :
    S ⊆ closure (offCuts p S) := by
  have hd₁ := regular_dense S hs (fun x => p x .radius₁) h₁
  have hd₂ := regular_dense S hs (fun x => p x .radius₂) h₂
  have hd₃ := regular_dense S hs (fun x => Factors.split (p x)) h₃
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨y,hyU,hy,hy₁⟩ := mem_closure_iff.mp (hd₁ hx) U hU hxU
  have hy' : ContinuousAt (fun w => p w .radius₁) y := (continuousAt_pi.mp (hc y hy)) _
  obtain ⟨z,⟨hz,hz₂⟩,hzU,hz₁⟩ := ((mem_closure_iff_frequently.mp (hd₂ hy)).and_eventually
    ((hU.eventually_mem hyU).and (hy'.eventually_ne hy₁))).exists
  have hz' : ContinuousAt (fun w => p w .radius₁) z := (continuousAt_pi.mp (hc z hz)) _
  have hz'' : ContinuousAt (fun w => p w .radius₂) z := (continuousAt_pi.mp (hc z hz)) _
  obtain ⟨w,⟨hw,hw₃⟩,hwU,hw₁,hw₂⟩ := ((mem_closure_iff_frequently.mp (hd₃ hz)).and_eventually
    ((hU.eventually_mem hzU).and
      ((hz'.eventually_ne hz₁).and (hz''.eventually_ne hz₂)))).exists
  exact ⟨w,hwU,hw,hw₁,hw₂,hw₃⟩

end Stability.Period.Routing
