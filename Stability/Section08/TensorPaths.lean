import Stability.Section08.TensorVelocity

/-! # Transfer of growth on the complete trajectories -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace BaseFlow
open Direction Base
variable {D : ℕ} {P : MvPolynomial (Fin k) ℤ} {q : ℝ → Direction k} {j : Fin k}
  {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

theorem convert_path (hp : Path D P q) (j : Fin k) :
    ∃ (v : ℝ → Coords k) (τ : ℝ → ℝ), Travels (velocity D P) v ∧
      v 0 = frame k (q 0) ∧ τ 0 = 0 ∧ StrictMono τ ∧ Function.Surjective τ ∧
      ∀ a b, (∫ t in τ a..τ b, reward D j (v t)) =
        ∫ s in a..b, rate D j (q s) := by
  let c (t : ℝ) := (speed (q t))⁻¹
  have hs (t : ℝ) : 0 < speed (q t) := lt_of_lt_of_le (by norm_num) (speed_bounds (hp.unit t)).1
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hp.flow t).continuousAt
  have hc : Continuous c := (speed_cont.comp hq).inv₀ fun t => (hs t).ne'
  have hpos : ∀ t, 0 < c t := fun t => inv_pos.mpr (hs t)
  have hon : Function.Surjective (clock c) := by
    apply clock_onto hc (by norm_num : (0:ℝ) < (9/4)⁻¹)
    intro t
    simpa only [one_div,c] using one_div_le_one_div_of_le (hs t) (speed_bounds (hp.unit t)).2
  have hh (t : ℝ) : HasDerivAt (frame k ∘ q)
      (c t • velocity D P (frame k (q t))) t := by
    rw [velocity_at,show c t = (speed (q t))⁻¹ from rfl,inv_smul_smul₀ (hs t).ne']
    exact (frame k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hp.flow t)
  obtain ⟨v,hv⟩ := clock_curve (f := velocity D P) hc hpos hh
  have htrav : Travels (velocity D P) v := by
    intro s
    obtain ⟨t,rfl⟩ := hon s
    rw [(hv t).1,Function.comp_apply,unit,hp.unit]
    exact ⟨rfl,(hv t).2⟩
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (htrav t).2.continuousAt
  refine ⟨v,clock c,htrav,by simpa using (hv 0).1,clock_zero _,clock_mono hc hpos,hon,?_⟩
  apply clock_integral hc ((reward_cont D j).comp hvc) (hp.rate_cont j)
  intro t
  simp only [Function.comp_apply,(hv t).1,reward_at,c]
  have := hs t
  field_simp

theorem through (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (j : Fin k)
    (x : Coords k) (hx : sq x = 1) : ∃ q, Travels (velocity D P) q ∧ q 0 = x := by
  obtain ⟨u,rfl⟩ := (frame k).surjective x
  obtain ⟨q,hq,rfl⟩ := path_exists D P ((unit u).symm.trans hx)
  obtain ⟨v,_,hv,hv₀,_⟩ := convert_path hq j
  exact ⟨v,hv,hv₀⟩

theorem finite (h : BoundedGrowth D P j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Coords k, sq x = 1 → ∀ a b : ℝ, a ≤ b →
      ∃ v : ℝ → Coords k, v b = x ∧ Travels (velocity D P) v ∧
        (∫ s in a..b, reward D j (v s)) ≤ M := by
  obtain ⟨M,hM⟩ := h
  refine ⟨max M 0,le_max_right _ _,fun x hx a b hab => ?_⟩
  obtain ⟨u,rfl⟩ := (frame k).surjective x
  obtain ⟨q,hq,rfl⟩ := path_exists D P ((unit u).symm.trans hx)
  obtain ⟨v,τ,hv,hv₀,hτ,hm,hs,hi⟩ := convert_path hq j
  refine ⟨fun t => v (t-b),by simpa using hv₀,fun t =>
    ⟨(hv _).1,(hv _).2.comp_sub_const t b⟩,?_⟩
  rw [intervalIntegral.integral_comp_sub_right (fun t => reward D j (v t)) b,sub_self]
  obtain ⟨s,hs⟩ := hs (a-b)
  have hle : s ≤ 0 := hm.le_iff_le.mp (by rw [hs,hτ]; linarith)
  rw [← hs,← hτ,hi]
  exact (intervals hM hq hle).trans (le_max_left _ _)

theorem infinite (h : ¬ BoundedGrowth D P j) (L : ℝ) :
    ∃ v, Travels (velocity D P) v ∧ ∃ t, 0 ≤ t ∧ L < ∫ s in (0:ℝ)..t, reward D j (v s) := by
  unfold BoundedGrowth at h
  push Not at h
  obtain ⟨q,hq,t,ht,hl⟩ := h L
  obtain ⟨v,τ,hv,_,hτ,hm,_,hi⟩ := convert_path hq j
  refine ⟨v,hv,τ t,hτ ▸ hm.monotone ht,?_⟩
  rw [← hτ,hi]
  exact hl

end BaseFlow

end Stability.Uniform.Tensor
