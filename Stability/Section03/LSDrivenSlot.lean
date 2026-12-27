import Stability.Section03.LSSafety

/-! Comparison of a solution of the pulse equation against a complete
elementary operation. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set

theorem driven_slot {w : List Letter} {α : Fin w.length → ℝ}
    {e : ℕ} {t : Time} {a b A C δ : ℝ} {x v : ℝ → State} {d : ℝ → ℝ}
    {K L H N : ℕ} (i : Fin w.length) (hab : a < b)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (v s) s)
    (h : ∀ s ∈ Icc a b, v s = driven w α H N ⟨e,t,x s⟩ s (d s))
    (hd : ∀ s ∈ Icc a b, |d s| ≤ δ)
    (hc : ∀ s ∈ Icc a b, Controlled w K H ⟨e,t,x s⟩)
    (hs : ∀ s ∈ Icc a b, SafeThroughout (w.get i)
      (⟨e,t,x s⟩,((t:ℝ)^H)⁻¹) ((t:ℝ)^L))
    (hA : 0 ≤ A)
    (htail : ∀ s ∈ Icc a b, ∀ j, j ≠ i → kernel t N (α j) s ≤ A/(t:ℝ)^N)
    (hdur : let r := remaining (kernel t N (α i)) b a
      r ≤ c ∧ c - r ≤ C/(t:ℝ)^N) :
    ‖x b - (w.get i).path e t ((t:ℝ)^H)⁻¹ (x a) c‖ ≤
      (4+exp 1+(t:ℝ)^L)*((δ + w.length*(A/(t:ℝ)^N*(t:ℝ)^K))*(b-a) +
        C/(t:ℝ)^N*(t:ℝ)^K) := by
  have hp := t.property
  apply single_slot (g := (w.get i).k) (d := (w.get i).speed e t ((t:ℝ)^H)⁻¹)
    hab (kernel_continuous hp N (α i)) (fun _ => (kernel_pos hp).le)
    hdur.1 hdur.2 (by positivity) (by positivity) hx hs
  · exact fun s h' => (hc s h' _ (w.get_mem i)).1
  intro s h'
  rw [h s h']
  exact (omitted (θ := s) (q := d s) (α := α) (N := N) (hc s h') i hA
    (htail s h')).trans (add_le_add (hd s h') le_rfl)

end Stability.Pulses.Word
