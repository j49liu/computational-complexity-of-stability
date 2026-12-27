import Stability.Section03.LSReparamDefs

/-! Lift the argument of the square of a nonvanishing plane curve.
Integrating its angular speed fixes the choice of lift. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate MeasureTheory intervalIntegral

def rotRate (x v : State) := 2*(x.1*v.2-x.2*v.1)/(x.1^2+x.2^2)
def rotCos (x : State) := (x.1^2-x.2^2)/(x.1^2+x.2^2)
def rotSin (x : State) := 2*x.1*x.2/(x.1^2+x.2^2)

theorem rot_pair {x : ℝ → State} {v : State} {s : ℝ}
    (h : HasDerivAt x v s) (hp : 0 < (x s).1^2+(x s).2^2) :
    HasDerivAt (fun u => rotCos (x u)) (-rotRate (x s) v * rotSin (x s)) s ∧
      HasDerivAt (fun u => rotSin (x u)) (rotRate (x s) v * rotCos (x s)) s := by
  have ha : HasDerivAt (fun u => (x u).1) v.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hb : HasDerivAt (fun u => (x u).2) v.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hq := (ha.pow 2).add (hb.pow 2)
  constructor
  · convert! ((ha.pow 2).sub (hb.pow 2)).div hq hp.ne' using 1
    unfold rotRate rotSin
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    field_simp
    ring
  · convert! ((ha.const_mul 2).mul hb).div hq hp.ne' using 1
    unfold rotRate rotCos
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    field_simp
    ring

variable {S : Set ℝ} {x v : ℝ → State} {s₀ α : ℝ}

def argument (x v : ℝ → State) (s₀ α s : ℝ) :=
  α + ∫ u in s₀..s, rotRate (x u) (v u)

@[simp] theorem argument_start : argument x v s₀ α s₀ = α := by simp [argument]

theorem rate_continuous (hx : ContinuousOn x S) (hv : ContinuousOn v S)
    (hp : ∀ s ∈ S, 0 < (x s).1^2+(x s).2^2) :
    ContinuousOn (fun s => rotRate (x s) (v s)) S :=
  (continuousOn_const.mul ((hx.fst.mul hv.snd).sub (hx.snd.mul hv.fst))).div
    ((hx.fst.pow 2).add (hx.snd.pow 2)) (fun s hs => (hp s hs).ne')

theorem argument_deriv (ho : IsOpen S) (hc : Convex ℝ S) (h₀ : s₀ ∈ S)
    (hr : ContinuousOn (fun s => rotRate (x s) (v s)) S) (s : ℝ) (hs : s ∈ S) :
    HasDerivAt (argument x v s₀ α) (rotRate (x s) (v s)) s := by
  have hseg : uIcc s₀ s ⊆ S := by
    rw [← segment_eq_uIcc]
    exact hc.segment_subset h₀ hs
  have hm := hr.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) ho.measurableSet s
  rw [ho.nhdsWithin_eq hs] at hm
  exact (integral_hasDerivAt_right (hr.mono hseg).intervalIntegrable hm
    (hr.continuousAt (ho.mem_nhds hs))).const_add α

theorem argument_trig (ho : IsOpen S) (hc : Convex ℝ S) (h₀ : s₀ ∈ S)
    (hx : ∀ s ∈ S, HasDerivAt x (v s) s)
    (hv : ContinuousOn v S) (hp : ∀ s ∈ S, 0 < (x s).1^2+(x s).2^2)
    (hcos : cos α = rotCos (x s₀)) (hsin : sin α = rotSin (x s₀)) (s : ℝ) (hs : s ∈ S) :
    cos (argument x v s₀ α s) = rotCos (x s) ∧
      sin (argument x v s₀ α s) = rotSin (x s) := by
  let θ := argument x v s₀ α
  let f := fun u => (cos (θ u)-rotCos (x u))^2 + (sin (θ u)-rotSin (x u))^2
  have hr := rate_continuous (HasDerivAt.continuousOn hx) hv hp
  have hf (u : ℝ) (hu : u ∈ S) : HasDerivAt f 0 u := by
    have ht : HasDerivAt θ (rotRate (x u) (v u)) u := argument_deriv ho hc h₀ hr u hu
    obtain ⟨ha,hb⟩ := rot_pair (hx u hu) (hp u hu)
    convert! ((ht.cos.sub ha).pow 2).add ((ht.sin.sub hb).pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  have h := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (show DifferentiableOn ℝ f S from fun u hu => (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hf u hu).deriv) hs h₀
  have h₁ : f s₀ = 0 := by simp [f,θ,hcos,hsin]
  rw [h₁] at h
  obtain ⟨h₂,h₃⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp h
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h₂),sub_eq_zero.mp (sq_eq_zero_iff.mp h₃)⟩

end Stability.Pulses.Word
