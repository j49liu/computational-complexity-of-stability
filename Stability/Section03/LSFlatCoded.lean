import Stability.Section03.LSFlat
import Stability.Section03.CodedArcs

/-! The fixed degree threshold may depend on the prescribed jet order.
The augmented compiler still has the original angular return estimates. -/
noncomputable section
namespace Stability.Pulses.Word
open Plane Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m : ℕ}

theorem flat_coded_arcs (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D J k : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ A : Coded P a D J d, ∀ e, Gaussian.ZeroJet k (Poly.field 2 (A.code e)) := by
  obtain ⟨Q,F,n,B,M,hB,hM,hQ,_,⟨U,V,W,g,rfl⟩,⟨w,H,N,hi⟩,h⟩ := cleared_return P a D J
  obtain ⟨d₀,hg⟩ := (g.flat k).exact_lists
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨f,ℓ,hf,hℓ,hc⟩ := hg d hd
  have hq (y : Chart) : 0 < value y.pt (mask^k * Q) := by
    rw [map_mul,map_pow]
    exact mul_pos (pow_pos (Common.mask_pos y) k) (hQ y)
  refine ⟨⟨mask^k * Q,(g.flat k).cleared,n,B,M,ℓ,f,⟨hB,hM⟩,hq,(g.flat k).on_planes,
    ⟨w,H,N,fun i => g.flat_implements k (hi i)⟩,fun e => (hc e).2.1,
    hf,hℓ,fun e => (hc e).1,fun e => (hc e).2.2,?_⟩,
    fun e => g.flat_jet k e (ℓ e) (hc e).2.2⟩
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin (d+1) => h i.val)] with T hT
  intro ht e he
  obtain ⟨hs,hu⟩ := hT ⟨ℓ e,Nat.lt_succ_of_le (hc e).1⟩ ht e he
  exact ⟨fun s u r hr => hs s u r (g.flat_arc k hr),fun r hr => hu r (g.flat_arc k hr)⟩

end Stability.Pulses.Word

