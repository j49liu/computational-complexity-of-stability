import Stability.Section05.PeriodGenerators

/-! # Existence and exact endpoints of the oval transports -/
noncomputable section
namespace Stability.Period.Oval
open Real Filter Set Topology MeasureTheory intervalIntegral

theorem half_iff (s x y : ℝ) : Half s x y ↔ y-x = s*halfPeriod := by
  refine ⟨Half.change,fun h => ?_⟩
  have hy : y = x+s*halfPeriod := by linarith
  rw [hy]
  have hi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable density volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (density_integrable.mono_set Ioc_subset_Ioi_self)
  refine ⟨fun t => x + s * ∫ u in (0:ℝ)..t, density u,by simp,?_,?_,?_⟩
  · have hh : IntegrableOn density (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioc]
      exact density_integrable.mono_set Ioc_subset_Ioi_self
    have h₁ := continuousOn_primitive_interval hh
    have h₀ : ContinuousWithinAt (fun t => ∫ u in (0:ℝ)..t, density u) (Ici 0) 0 := by
      rw [uIcc_of_le zero_le_one] at h₁
      exact (h₁ 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE zero_lt_one)
    exact continuousWithinAt_const.add (continuousWithinAt_const.mul h₀)
  · intro t ht
    have ht' : 0 < t := ht
    have hm : StronglyMeasurable density := by
      unfold density
      exact Measurable.stronglyMeasurable (by fun_prop)
    have hc : ContinuousAt density t := by
      unfold density
      exact (continuousAt_id.rpow_const (Or.inl ht'.ne')).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl
          (by change (1:ℝ)+t ≠ 0; positivity)))
    rw [pullback ht']
    exact ((integral_hasDerivAt_right (hi _ ht'.le) hm.stronglyMeasurableAtFilter hc).const_mul
      s).const_add x
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (intervalIntegral_tendsto_integral_Ioi 0 density_integrable tendsto_id))

def Twice (s x y : ℝ) :=
  ∃ a b c, Half s x a ∧ Half (-s) b a ∧ Half s b c ∧ Half (-s) y c

theorem twice_iff (s x y : ℝ) : Twice s x y ↔ y = x+s*period := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hd⟩
    exact doubled ha hb hc hd
  intro h
  unfold period at h
  refine ⟨x+s*halfPeriod,x+2*s*halfPeriod,x+3*s*halfPeriod,?_⟩
  simp only [half_iff]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  rw [h]
  ring

end Stability.Period.Oval

namespace Stability.Period

theorem generator_system (P : ℝ) :
    ∃ (a : Actions) (x y w z : ℝ → ℝ), RealLoop x y w z ∧ a.P = P ∧ a.p = Oval.period ∧
      (∀ X : ℝ × ℝ, a.step X .base =
        (P+x 1*(X.1-P)+w 1*X.2, y 1*(X.1-P)+z 1*X.2)) ∧
      (∀ l r q : ℝ, Oval.Twice 1 l r ↔ a.step (l,q) .first = (r,q)) ∧
      (∀ l r q : ℝ, Oval.Twice (Real.sqrt 2) l r ↔ a.step (l,q) .second = (r,q)) := by
  obtain ⟨x,y,w,z,h⟩ := real_loop_exists
  obtain ⟨a,ha,hp,hh,_⟩ := h.generators P
  refine ⟨a,x,y,w,z,h,ha,hp,hh,?_,?_⟩ <;>
    intro l r q <;> simp [Oval.twice_iff,Actions.step,hp,eq_comm]

end Stability.Period
