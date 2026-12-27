import Stability.Section06.PeriodExecution

/-! # Connectors to the chosen base point

Transport from the auxiliary point along an oval to the chosen
radius is horizontal. Moving either oval back to the auxiliary
radius, going twice around it, and returning along the connector
realizes the same translation. -/
noncomputable section
namespace Stability.Period.Branch
open Set MeasureTheory intervalIntegral Extension

def slope (c s : ℝ) := (-2*(4*s^3/c))/(height c 0 s)

def connector (c r x y : ℝ) :=
  ∃ X : ℝ → ℝ, X 0 = x ∧ X r = y ∧ ∀ s ∈ Icc 0 r, HasDerivAt X
    (first s (K c s) (height c 0 s) 0 1 1 (slope c s) 0 0) s

variable {c r : ℝ}

theorem Small.connector_data (hr : Small c r) {s : ℝ} (hs : s ∈ Icc 0 r) :
    curve 0 1 (height c 0 s) (K c s) ∧
    HasDerivAt (height c 0) (slope c s) s ∧
    first s (K c s) (height c 0 s) 0 1 1 (slope c s) 0 0 = F₁ c 0 s ∧
    second s (K c s) (height c 0 s) 0 1 1 (slope c s) 0 0 = 0 := by
  have hp := hr.safe 0 hs
  have hu : U 0 = 0 := by simp [U]
  have hv : V 0 = 1 := by simp [V]
  have hc : curve 0 1 (height c 0 s) (K c s) := by
    simpa only [hu,hv,height] using Y_curve hp
  have hk : HasDerivAt (K c) (4*s^3/c) s := by
    unfold K
    simpa using ((hasDerivAt_id' s).pow 4).div_const c
  refine ⟨hc,?_,?_,by simp [second]⟩
  · unfold height
    simpa [hu,hv,slope,height] using in_radius hk hp
  have hn := hr.nonzero 0 hs
  have ha := A_ne hc (by norm_num)
  have hy : height c 0 s ^ 2 = 1 - 4*K c s := by simpa [curve] using hc
  unfold first F₁ S₁ slope
  simp only [H,mul_zero,add_zero,zero_div,sub_zero,mul_one]
  field_simp
  rw [hy]
  unfold A K
  ring

theorem Small.connector_iff (hr : Small c r) (x y : ℝ) :
    connector c r x y ↔ y = x + P₁ c r 0 := by
  have hi := hr.smooth.1.int hr.radius 0
  have hd {s : ℝ} (hs : s ∈ Icc 0 r) :
      ContinuousAt (F₁ c 0) s :=
    (hr.smooth.1 0 s hs).comp (f := fun z => (0,z))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  constructor
  · rintro ⟨X,hx,hy,h⟩
    have he := integral_eq_sub_of_hasDerivAt (f := X) (f' := F₁ c 0)
      (a := 0) (b := r) (by
        rw [uIcc_of_le hr.radius]
        intro s hs
        rw [← (hr.connector_data hs).2.2.1]
        exact h s hs) hi
    rw [hx,hy] at he
    rw [P₁,he]
    ring
  intro hy
  refine ⟨fun s => x + (∫ u in (0:ℝ)..s, F₁ c 0 u),by simp,hy.symm,?_⟩
  intro s hs
  rw [(hr.connector_data hs).2.2.1]
  have hm : StronglyMeasurable (F₁ c 0) := by
    unfold F₁ S₁
    exact Measurable.stronglyMeasurable (measurable_const.div
      ((height_cont c).comp (continuous_const.prodMk continuous_id)).measurable)
  have hi' : IntervalIntegrable (F₁ c 0) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact fun t ht => (hd ⟨ht.1,ht.2.trans hs.2⟩).continuousWithinAt
  exact (integral_hasDerivAt_right hi' hm.stronglyMeasurableAtFilter (hd hs)).const_add x

theorem Small.based_oval (hr : Small c r) (scale : ℝ) (x y : ℝ × ℝ) :
    oval scale (P₁ c r 0) x y ↔
      x.2 = y.2 ∧ ∃ u v, connector c r u x.1 ∧ Oval.Twice scale u v ∧ connector c r v y.1 := by
  simp only [oval,hr.connector_iff]
  constructor
  · exact fun h => ⟨h.2,_,_,(sub_add_cancel _ _).symm,h.1,(sub_add_cancel _ _).symm⟩
  rintro ⟨he,u,v,hx,ho,hy⟩
  rw [hx,hy,add_sub_cancel_right,add_sub_cancel_right]
  exact ⟨ho,he⟩

end Stability.Period.Branch
