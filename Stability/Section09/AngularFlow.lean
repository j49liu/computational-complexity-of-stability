import Stability.Section09.AngularField

/-! # Completeness on the sphere of squared radius five -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

def sphere (N H : ℕ) := {v : Point N H | size v = 5}

theorem sphere_compact : IsCompact (sphere N H) := compact_size _

instance : CompactSpace (sphere N H) := isCompact_iff_compactSpace.mp sphere_compact

namespace Rotor
variable (A : Rotor N H)

theorem flow (e b : ℝ) :
    ∃ ϕ : Flow ℝ (sphere N H), Generates ϕ (A.B e b) := by
  refine flow_on sphere_compact (A.smooth e b) ?_
  intro v w hv hw hd t
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let f := fun s => 2 * w s * excess (v s)
  have hf : Continuous f := (continuous_const.mul hw).mul (excess_form.contDiff.continuous.comp hc)
  have h (s : ℝ) : HasDerivAt (fun r => size (v r) - 5) (f s * (size (v s) - 5)) s := by
    apply ((size_deriv (hd s)).sub_const 5).congr_deriv
    rw [prod_smul,A.prod_field]
    unfold f
    ring
  have he := scalar_linear hf h t 0
  rw [show size (v 0) = 5 from hv,sub_self,zero_mul] at he
  exact sub_eq_zero.mp he

def vector (e : ℕ) := A.B e (A.core.β e)

structure Path (e : ℕ) (v : ℝ → Point N H) : Prop where
  unit : ∀ t, size (v t) = 5
  deriv : ∀ t, HasDerivAt v (A.vector e (v t)) t

theorem path_of_flow {e : ℕ} {ϕ : Flow ℝ (sphere N H)} (hf : Generates ϕ (A.vector e))
    (x : sphere N H) : A.Path e (fun t => (ϕ t x).val) :=
  ⟨fun t => (ϕ t x).property,hf x⟩

namespace Path
variable {A : Rotor N H} {e : ℕ} {v : ℝ → Point N H} (h : A.Path e v)
include h

theorem cont : Continuous v := continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt

theorem sizes (t : ℝ) (i : Node) : HasDerivAt (fun u => mass i (v u))
    (2 * growth i (v t) * mass i (v t)) t := by
  apply (size_deriv (pieces_deriv.mp (h.deriv t) i)).congr_deriv
  rw [vector,A.prod_block,mul_assoc]

theorem pilot (t : ℝ) (i : Slot) (hi : i = .a ∨ i = .b) :
    HasDerivAt (fun u => piece (v u) (some i))
      (growth (some i) (v t) • piece (v t) (some i)) t := by
  have hd := pieces_deriv.mp (h.deriv t) (some i)
  rwa [vector,A.frozen _ _ _ i hi] at hd

theorem picks (t : ℝ) (i : Node) : HasDerivAt (fun u => pick i (v u))
    (2 * growth i (v t) * pick i (v t)) t := by
  rcases i with _ | (_ | _ | _ | _)
  · exact h.sizes t none
  · apply ((hasDerivAt_pi.mp (h.pilot t .a (.inl rfl)) 0).pow 2).congr_deriv
    norm_num [Pi.smul_apply,smul_eq_mul,pick,first,second,tail,piece]
    ring
  · apply ((hasDerivAt_pi.mp (h.pilot t .b (.inr rfl)) 0).pow 2).congr_deriv
    norm_num [Pi.smul_apply,smul_eq_mul,pick,first,second,tail,piece]
    ring
  · exact h.sizes t (some .y)
  · exact h.sizes t (some .u)

end Path

end Rotor

end Angular
end Stability.Reward
