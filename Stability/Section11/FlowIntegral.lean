import Stability.Section11.FlowOne

/-! Analytic dependence of the integral follows from the time-one
map of the field with one additional scalar coordinate. -/
noncomputable section
namespace Stability.Average.Flow
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {x : E} {γ : ℝ → E}

open intervalIntegral

def lift (F : E → E) (V : E → ℝ) (z : E × ℝ) := (F z.1,V z.1)

def clipped (g : ℝ → ℝ) (s : ℝ) := g (max 0 s)

def record (Φ : E → ℝ → E) (V : E → ℝ) (z : E × ℝ) (t : ℝ) :=
  (Φ z.1 t,z.2 + ∫ s in (0:ℝ)..t, clipped (V ∘ Φ z.1) s)

omit [CompleteSpace E] in
theorem solves_record {V : E → ℝ} (hv : Continuous V) {Φ : E → ℝ → E}
    (hΦ : ∀ y, ODE.Solves F y (Φ y)) (z : E × ℝ) :
    ODE.Solves (lift F V) z (record Φ V z) := by
  refine ⟨by simp [record,(hΦ z.1).1],fun t ht => ?_⟩
  let g := clipped (V ∘ Φ z.1)
  have hc : Continuous g := (hv.comp_continuousOn (hΦ z.1).2.continuousOn).comp_continuous
    (continuous_const.max continuous_id) (fun t => le_max_left (0:ℝ) t)
  have hd := integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht' : g t = V (Φ z.1 t) := by simp [g,clipped,max_eq_right (show 0 ≤ t from ht)]
  rw [ht'] at hd
  exact ((hΦ z.1).2 t ht).prodMk (hd.const_add z.2).hasDerivWithinAt

theorem analytic_integral {V : E → ℝ} (hF : ∀ x, AnalyticAt ℝ F x)
    (hV : ∀ x, AnalyticAt ℝ V x) (hf : F 0 = 0) (hv : V 0 = 0)
    {Φ : E → ℝ → E} (hΦ : ∀ y, ODE.Solves F y (Φ y)) :
    AnalyticAt ℝ (energy Φ V) 0 := by
  have ha (z : E × ℝ) : AnalyticAt ℝ (lift F V) z :=
    ((hF z.1).comp analyticAt_fst).prod ((hV z.1).comp analyticAt_fst)
  have hc : ContDiff ℝ 1 (lift F V) := contDiff_iff_contDiffAt.mpr fun z => (ha z).contDiffAt
  have hz : lift F V 0 = 0 := by simp [lift,hf,hv]
  have hs := time_one (ha 0) hz hc.locallyLipschitz
    (solves_record (continuous_iff_continuousAt.mpr fun x => (hV x).continuousAt) hΦ)
  have hi : AnalyticAt ℝ (fun x : E => (x,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  have ht : AnalyticAt ℝ (fun x : E => (record Φ V (x,0) 1).2) 0 :=
    analyticAt_snd.comp (hs.comp_of_eq hi rfl)
  apply ht.congr
  filter_upwards with x
  simp only [record,zero_add,energy]
  apply integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun s h => by simp [clipped,max_eq_right h.1]

end Stability.Average.Flow
