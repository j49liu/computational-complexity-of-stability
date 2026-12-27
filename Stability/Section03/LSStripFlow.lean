import Stability.Section03.LSGeneralReturn
import Stability.Section03.LSCompactCoefficients

/-! Local solutions with a uniform lifespan on a bounded strip.
Only the first coordinate is clipped. The lifted angle is free. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows
open Metric

def trim (R : ℝ) (x : State) : State := (max (-R) (min R x.1),x.2)

theorem trim_le {R : ℝ} (hr : 0 ≤ R) (x : State) : |(trim R x).1| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem trim_eq {R : ℝ} {x : State} (h : |x.1| ≤ R) : trim R x = x := by
  simp [trim,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem trim_cont (R : ℝ) : LipschitzWith 1 (trim R) := by
  simpa [trim] using! ((LipschitzWith.prod_fst.const_min R).const_max (-R)).prodMk
    (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))

theorem lifted_curve (F : ℝ × State → State) (hf : LocallyLipschitz F)
    {M : ℝ} (hb : ∀ t x, ‖F (t,x)‖ ≤ M) (a : ℝ) (z : State) :
    ∃ x : ℝ → State, x a = z ∧ ∀ s ∈ Icc a (a+c), HasDerivAt x (F (s,x s)) s := by
  let I := Icc (a-1) (a+c+1)
  have hc := c_pos
  let t₀ : I := ⟨a,by constructor <;> linarith⟩
  let L := Real.toNNReal M
  let A := Real.toNNReal ((L : ℝ)*(c+1))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((show IsCompact I from isCompact_Icc).prod (isCompact_closedBall z A)) hf.locallyLipschitzOn
  have hp : IsPicardLindelof (fun t x => F (t,x)) t₀ z A 0 L K := by
    refine ⟨fun t ht x hx y hy => ?_,fun x _ => ?_,
      fun t _ x _ => (hb _ _).trans (Real.le_coe_toNNReal _),?_⟩
    · simpa [Prod.edist_eq] using hK (x := (t,x)) ⟨ht,hx⟩ (y := (t,y)) ⟨ht,hy⟩
    · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    change (L:ℝ) * max (a+c+1-a) (a-(a-1)) ≤ (A:ℝ) - 0
    rw [sub_zero,show a+c+1-a = c+1 by ring,max_eq_left (by linarith)]
    exact Real.le_coe_toNNReal _
  obtain ⟨x,hx,hx'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨x,hx,fun s hs => ?_⟩
  have hn : s ∈ Ioo (a-1) (a+c+1) := by constructor <;> linarith [hs.1,hs.2]
  exact (hx' s (Ioo_subset_Icc_self hn)).hasDerivAt (Icc_mem_nhds hn.1 hn.2)

end Stability.Pulses.Word
