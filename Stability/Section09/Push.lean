import Stability.Section09.Excess

/-! # Odd extension of the four-block field and even extension of the reward -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

structure Rotor (N H : ℕ) where
  core : Setup N H
  d : ℕ
  odd : Odd d
  field : VClear (withInputs core.Z) d
  reward : Clears core.R (d+1)

theorem rotor (C : Setup N H) : Nonempty (Rotor N H) := by
  obtain ⟨n,hz,hr⟩ := (C.z_inputs.clear.and C.r_form.clears).exists
  exact ⟨C,2*n+1,⟨n,rfl⟩,hz.raise (by omega),Clears.raise (d := n) hr (by omega)⟩

namespace Rotor
variable (A : Rotor N H)

def push (e b : ℝ) (v : Point N H) :=
  head v ^ A.d • A.core.Z e b (chart v)

def observe (v : Point N H) := head v ^ (A.d+1) * A.core.R (chart v)

theorem push_form {e b : Vec ι → ℝ} {v : Vec ι → Point N H}
    (he : Form e) (hb : Form b) (hv : VForm v) :
    VForm (fun x => A.push (e x) (b x) (v x)) := by
  have hh := head_form.comp hv
  exact A.field.use (y := fun x => cap (e x) (cap (b x) (chart (v x)))) hh
    (clear_cap hh he (clear_cap hh hb (clear_ratio hh (tail_form.comp hv))))

theorem observe_form : Form A.observe :=
  A.reward (y := chart) head_form (clear_ratio head_form tail_form)

theorem push_neg (e b : ℝ) (v : Point N H) : A.push e b (-v) = -A.push e b v := by
  rw [push,chart_neg,show head (-v) = -head v from rfl,A.odd.neg_pow,neg_smul]
  rfl

theorem observe_neg (v : Point N H) : A.observe (-v) = A.observe v := by
  rw [observe,chart_neg,show head (-v) = -head v from rfl,pow_succ,A.odd.neg_pow,neg_mul_neg,
    ← pow_succ]
  rfl

variable {v : Point N H}

theorem push_eq (e b : ℝ) (h : Balanced v) :
    A.push e b v = head v • A.core.Z e b (chart v) := by
  obtain ⟨k,hk⟩ := A.odd
  rw [push,hk,pow_succ,pow_mul,h.sq,one_pow,one_mul]

theorem observe_eq (h : Balanced v) : A.observe v = A.core.R (chart v) := by
  obtain ⟨k,hk⟩ := A.odd
  rw [observe,hk,pow_succ,pow_succ,pow_mul,h.sq,one_pow,one_mul,← sq,h.sq,one_mul]

theorem push_fixed (e b : ℝ) (i : Slot) (hi : i = .a ∨ i = .b) :
    piece (A.push e b v) i = 0 := by
  change head v ^ A.d • piece (A.core.Z e b (chart v)) i = 0
  rcases hi with rfl|rfl <;> exact smul_zero _

end Rotor

end Angular
end Stability.Reward

