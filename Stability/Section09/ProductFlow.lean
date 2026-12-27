import Stability.Section09.ProductSmooth
import Stability.Section09.CompactFlow

/-! # A complete polynomial flow on each parameter level -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

variable {N H : ℕ}

def level (N H : ℕ) (q : ℝ) := {v : State N H | OnProduct v ∧ label v = q}

theorem product_closed : IsClosed {v : State N H | OnProduct v} := by
  unfold OnProduct
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (size_continuous.comp (piece_cont i)) continuous_const

theorem level_compact (q : ℝ) : IsCompact (level N H q) :=
  (compact_size 4).of_isClosed_subset
    (product_closed.inter (isClosed_eq label_form.contDiff.continuous continuous_const))
    (fun _ hx => product_size hx.1)

theorem fixed_of_zero [Fintype ι] {x : ℝ → Vec ι} (h : ∀ t, HasDerivAt x 0 t) (t : ℝ) : x t = x 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

namespace Setup
variable {C : Setup N H} {e b : ℝ} {v : ℝ → State N H} {w : ℝ → ℝ}

theorem frozen (hd : ∀ t, HasDerivAt v (w t • C.Z e b (v t)) t) (t : ℝ) :
    first (v t) = first (v 0) ∧ second (v t) = second (v 0) := by
  have hz (i : Slot) (hi : i = .a ∨ i = .b) : piece (v t) i = piece (v 0) i := by
    refine fixed_of_zero (x := fun t => piece (v t) i) (fun s => ?_) t
    apply ((pieces_deriv.mp (hd s)) i).congr_deriv
    change w s • piece (C.Z e b (v s)) i = 0
    rcases hi with rfl|rfl <;> exact smul_zero _
  rw [first,first,second,second,hz .a (.inl rfl),hz .b (.inr rfl)]
  exact ⟨rfl,rfl⟩

theorem product_stays (h₀ : OnProduct (v 0)) (hc : Continuous w)
    (hd : ∀ t, HasDerivAt v (w t • C.Z e b (v t)) t) (t : ℝ) : OnProduct (v t) := by
  intro i
  let f := fun s => -2 * w s * C.normal e b i (v s)
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hf : Continuous f := (continuous_const.mul hc).mul ((C.normal_cont e b i).comp hv)
  have h (s : ℝ) : HasDerivAt (fun r => 1 - size (piece (v r) i))
      (f s * (1 - size (piece (v s) i))) s := by
    apply ((size_deriv (pieces_deriv.mp (hd s) i)).const_sub 1).congr_deriv
    change -(2 * prod (piece (v s) i) (w s • piece (C.Z e b (v s)) i)) = _
    rw [prod_smul,C.prod_z]
    unfold f
    ring
  have he := scalar_linear hf h t 0
  rw [h₀ i,sub_self,zero_mul] at he
  exact (sub_eq_zero.mp he).symm

theorem flow (C : Setup N H) (e b q : ℝ) :
    ∃ ϕ : Flow ℝ (level N H q), Generates ϕ (C.Z e b) := by
  refine flow_on (level_compact q) (C.smooth e b) ?_
  intro v w h₀ hc hd t
  obtain ⟨ha,hb⟩ := frozen hd t
  exact ⟨product_stays h₀.1 hc hd t,by rw [label,ha,hb]; exact h₀.2⟩


end Setup
end Stability.Reward
