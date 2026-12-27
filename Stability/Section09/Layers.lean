import Stability.Section09.OddLift

/-! # Three homogeneous parts of the physical polynomial -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

namespace Rotor
variable (A : Rotor N H)

def bottom (e b : ℝ) (v : Point N H) :=
  A.B e b v - (tagged v)^2 • v

def middle (_e _b : ℝ) (v : Point N H) :=
  (weight v * tagged v * A.observe v) • v

theorem bottom_odd : OddField A.bottom := by
  intro e b v
  rw [bottom,A.odd_field,tagged_neg,smul_neg,bottom]
  abel

theorem middle_odd : OddField A.middle := by
  intro e b v
  rw [middle,weight_neg,tagged_neg,A.observe_neg,smul_neg]
  rfl

theorem bottom_form : VForm (withInputs A.bottom) := by
  have hx := (VForm.id (ι := Inputs (Five N H))).drop.drop
  exact (A.field_form (Form.var none) (Form.var (some none)) hx).sub
    (VForm.scale ((tagged_form.comp hx).pow 2) hx)

theorem middle_form : VForm (withInputs A.middle) := by
  have hx := (VForm.id (ι := Inputs (Five N H))).drop.drop
  exact VForm.scale (((weight_form.mul tagged_form).mul A.observe_form).comp hx) hx

structure Degree (m : ℕ) : Prop where
  pos : 1 ≤ m
  bottom : VClear (withInputs A.bottom) (2*m+1)
  middle : VClear (withInputs A.middle) (2*m+1)

theorem degree : ∃ m, A.Degree m := by
  obtain ⟨m,hm,hb,ht⟩ := ((eventually_ge_atTop 1).and
    (A.bottom_form.clear.and A.middle_form.clear)).exists
  exact ⟨m,hm,hb.raise (by omega),ht.raise (by omega)⟩

def low (m : ℕ) := Angular.lift (2*m+1) A.bottom
def mid (m : ℕ) (e b : ℝ) (x : Point N H) :=
  V x • Angular.lift (2*m+1) A.middle e b x
def highest (m : ℕ) (x : Point N H) := -(V x ^ (m+2)) • x

def physical (m : ℕ) (e b : ℝ) (x : Point N H) :=
  A.low m e b x + A.mid m e b x + highest m x

variable {A : Rotor N H} {m : ℕ}

theorem Degree.low (h : A.Degree m) : VForm (withInputs (A.low m)) :=
  lift_form ⟨_,rfl⟩ A.bottom_odd h.bottom

theorem Degree.mid (h : A.Degree m) : VForm (withInputs (A.mid m)) :=
  VForm.scale (V_form.comp VForm.id.drop.drop) (lift_form ⟨_,rfl⟩ A.middle_odd h.middle)

theorem highest_form (m : ℕ) : VForm (highest (N := N) (H := H) m) :=
  VForm.scale (V_form.pow _).neg VForm.id

theorem Degree.physical (h : A.Degree m) : VForm (withInputs (A.physical m)) :=
  (h.low.add h.mid).add ((highest_form m).comp VForm.id.drop.drop)

theorem low_scale (A : Rotor N H) (m : ℕ) (e b : ℝ) : Homogeneous (2*m+1) (A.low m e b) :=
  lift_scale ⟨_,rfl⟩ A.bottom_odd e b

theorem mid_scale (A : Rotor N H) (m : ℕ) (e b : ℝ) : Homogeneous (2*m+3) (A.mid m e b) := by
  intro c x
  rw [mid,V_smul,lift_scale ⟨m,rfl⟩ A.middle_odd e b c x,mid,smul_smul,smul_smul]
  rw [show 2*m+3 = 2*m+1+2 by omega,pow_add]
  congr 1
  ring

theorem highest_scale (m : ℕ) :
    Homogeneous (2*m+5) (highest (N := N) (H := H) m) := by
  intro c x
  rw [highest,V_smul,highest,smul_smul,smul_smul,mul_pow,← pow_mul,
    show 2*m+5 = 2*(m+2)+1 by omega,pow_succ]
  congr 1
  ring

end Rotor

end Angular
end Stability.Reward
