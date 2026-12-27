import Stability.Section07.AngleMarks
import Stability.Section07.Attraction
import Stability.AppendixA.PortTape

/-! Specialize the abstract radial tests to a binary tape and to the
geometrically decreasing sequence of inspection scales. -/
noncomputable section
namespace Stability.Radial
open Rates.Universal PortWalk Angle

def ofTape {e n : ℕ} {Q : Type} [Fintype Q] (m : Tape.Machine Q)
    (h : (∃ v, Infinite m.run v) ↔ ¬ U e n) : Machine e n := by
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  exact { V := Tape.Config Q, next := m.run, ports := m.ports,
          closed := m.closed_graph, detects := h }

variable {R D δ w M A B c : ℝ} {T : ℕ → ℕ}

/-- One exponent works for every input and every length, even though
the lower bound on radius supplied by the barrier depends on both. -/
theorem protected_scales (hT : StrictMono T) (hD : 0 < D) (hD' : D ≤ 1)
    (hR : 1000 < R) (hδ : 0 < δ) (hδ' : δ < 1/100) (hM : 0 < M) (hM' : M ≤ 100)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hw : 0 < w) (hs : w < δ / 100)
    (J p : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 8 * J + 1 < k ∧ ∀ e n : ℕ,
      let Q := (scales e hT hD hR hδ hδ' hM hM').q n
      ∀ r : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → Barrier.Trace Q δ w (A * (2 * Q) ^ (k - 4 * J))
          (c * Q ^ (8 * J)) (B * ((T n : ℝ) + 1) ^ p) (r t)) → Protected Q r := by
  obtain ⟨k₀,hk₀⟩ := Barrier.uniform_cost (show 2 < R by linarith) hA hB hc hw J p
  refine ⟨k₀,fun k hk => ⟨(hk₀ k hk).1,?_⟩⟩
  intro e n Q r h
  have hq : 0 < Q := scale_pos hD (by linarith : 0 < R) _
  have hle : Q ≤ 1 / R ^ (T n + 1) := scale_bound hD hD' (by linarith) e _
  exact ⟨δ,w,_,_,_,hδ,hw,hs,by positivity,by positivity,(hk₀ k hk).2 _ _ hq hle,h⟩

end Stability.Radial
