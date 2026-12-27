import Stability.Section03.LSReparamInverse
import Stability.Section03.LSReparamSpeed

/-! From a physical solution on the complement of both stationary planes
to a single continuous choice of angles and all its angular slices. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate

variable {S : Set ℝ} {D : Formula} {F : Four} {ℓ e H N : ℕ} {t : Time}
  {p : ℝ → Point} {w : List Letter}

theorem lift_interval (hi : Implements D F w ℓ H N) (ho : IsOpen S) (hv : Convex ℝ S)
    (he : ∀ s ∈ S, p s input = (e:ℝ))
    (hz : ∀ s ∈ S, zSq (p s) = (t.val)⁻¹)
    (hw : ∀ s ∈ S, 0 < wSq (p s))
    (hχ : ∀ s ∈ S, 0 < chi ℓ (p s))
    (hd : ∀ s ∈ S, HasDerivAt (fun u => raw (p u)) (F.read (p s)) s)
    {s₀ : ℝ} (h₀ : s₀ ∈ S) (y : Chart) (hy : y.pt = p s₀) :
    ∃ θ φ, θ s₀ = y.θ ∧ φ s₀ = y.x.2 ∧ Lifted D F ℓ e t p S θ φ := by
  classical
  let z := fun s => (raw (p s)).1
  let q := fun s => (raw (p s)).2
  let z' := fun s => (F.read (p s)).1
  let q' := fun s => (F.read (p s)).2
  let θ := argument z z' s₀ y.θ
  let φ := argument q q' s₀ y.x.2
  have hc := HasDerivAt.continuousOn hd
  have hf := read_continuous F he hc
  have dz : ∀ s ∈ S, HasDerivAt z (z' s) s := fun s hs =>
    (ContinuousLinearMap.fst ℝ State State).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  have dq : ∀ s ∈ S, HasDerivAt q (q' s) s := fun s hs =>
    (ContinuousLinearMap.snd ℝ State State).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  have hp (s : ℝ) (hs : s ∈ S) : 0 < (z s).1^2 + (z s).2^2 := by
    change 0 < zSq (p s)
    rw [hz s hs]
    exact inv_pos.mpr t.property
  have hθ := argument_trig ho hv h₀ dz hf.fst hp
    (α := y.θ) (by unfold z; rw [← hy]; exact y.clock_cos)
    (by unfold z; rw [← hy]; exact y.clock_sin)
  have hφ := argument_trig ho hv h₀ dq hf.snd hw
    (α := y.x.2) (by unfold q; rw [← hy]; exact y.phase_cos)
    (by unfold q; rw [← hy]; exact y.phase_sin)
  let f (s : ℝ) : Chart := if hs : s ∈ S then
    ⟨e,t,(wSq (p s),φ s),θ s,p s,he s hs,hz s hs,rfl,hw s hs,
      (hθ s hs).1,(hθ s hs).2,(hφ s hs).1,(hφ s hs).2⟩ else y
  have hfx (s : ℝ) (hs : s ∈ S) : (f s).pt = p s ∧ (f s).x = (wSq (p s),φ s) ∧
      (f s).e = e ∧ (f s).t = t ∧ (f s).θ = θ s := by
    simp [f,hs]
  refine ⟨θ,φ,argument_start,argument_start,parametrized ho hv f hfx ?_ hd ?_ ?_ ?_⟩
  · intro s hs
    exact (argument_deriv (x := q) (v := q') (α := y.x.2) ho hv h₀
      (rate_continuous hc.snd hf.snd hw) s hs).differentiableAt
  · intro s hs
    have hr := clock_rate hi (f s)
    rw [(hfx s hs).1] at hr
    rw [← hr]
    exact argument_deriv (x := z) (v := z') ho hv h₀
      (rate_continuous hc.fst hf.fst hp) s hs
  · exact (observable_continuous D he hc).mul ((continuousOn_const.add hc.fst.fst).pow ℓ)
  · intro s hs
    have hd' := (hi (f s)).1
    rw [(hfx s hs).1] at hd'
    exact mul_pos hd' (hχ s hs)

end Stability.Pulses.Word
