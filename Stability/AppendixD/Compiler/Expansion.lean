import Stability.AppendixD.Compiler.Cleared
import Stability.AppendixD.Compiler.Layers

/-! # Three odd homogeneous layers and one optional even correction -/
noncomputable section
namespace Stability.Isolation.Compiler.Cleared
open Stability.Isolation.Geometry Filter

variable (p : Cleared)

def low : ScalarFamily := fun e x =>
  0 - p.S e x ^ p.r * (p.H e x * p.D e x) * p.S e x - p.loss e x

def middle : ScalarFamily := fun e x => p.S e x ^ p.r * p.homU e x

def high : ScalarFamily := fun e x => 0 - p.S e x ^ p.r * (p.H e x * p.D e x)

theorem low_sphere : Sphere p.low :=
  (Sphere.zero.sub (((p.parameter.pow _).mul (p.h_sphere.mul p.den)).mul p.parameter)).sub
    p.loss_sphere

theorem middle_sphere : Sphere p.middle := (p.parameter.pow _).mul p.radial_sphere
theorem high_sphere : Sphere p.high :=
  Sphere.zero.sub ((p.parameter.pow _).mul (p.h_sphere.mul p.den))

def first (ℓ : ℕ) := layer ℓ p.low p.D p.V
def second (ℓ : ℕ) := layer (ℓ+1) p.middle 0 0
def third (ℓ : ℕ) := layer (ℓ+2) p.high 0 0
def fourth (ℓ : ℕ) := correction (ℓ+2) p.loss

theorem hom_eq (ℓ e : ℕ) :
    (p.homogeneous ℓ e).field = layer ℓ (p.homU-p.loss) p.D p.V e := by
  funext x
  simp only [homogeneous,model,Model.field,Model.A,Model.B,Model.C,Model.correction,
    Bool.false_eq_true,ite_false,add_zero,layer,Pi.sub_apply,loss,S]

theorem odd_eq (ℓ e : ℕ) :
    (p.general false ℓ e).field = p.first ℓ e + p.second ℓ e + p.third ℓ e := by
  funext x
  simp only [general,model,Model.field,Model.A,Model.B,Model.C,Model.correction,
    Bool.false_eq_true,ite_false,add_zero,first,second,third,layer,Pi.add_apply,Pi.zero_apply,
    mul_zero,zero_div,rotate_add]
  congr 1
  unfold genU low middle high homU loss S
  ring

theorem even_eq (ℓ e : ℕ) :
    (p.general true ℓ e).field = (p.general false ℓ e).field + p.fourth ℓ e := by
  funext x
  simp only [general,model,Model.field,Model.A,Model.B,Model.C,Model.correction,
    Bool.false_eq_true,ite_false,ite_true,add_zero,fourth,correction,Pi.add_apply,rotate_add]
  congr 1
  unfold loss S
  ring

theorem hom_homogeneous (ℓ e : ℕ) :
    Homogeneous (2*ℓ+1) (p.homogeneous ℓ e).field := by
  rw [p.hom_eq]
  exact layer_homogeneous (p.radial_sphere.sub p.loss_sphere) p.den p.v_sphere _ _

theorem hom_lists : ∀ᶠ ℓ : ℕ in atTop, Lists (fun e => (p.homogeneous ℓ e).field) := by
  simp_rw [p.hom_eq]
  exact layer_lists (p.radial_sphere.sub p.loss_sphere) p.den p.v_sphere

structure Printed (ℓ : ℕ) : Prop where
  one : Lists (p.first ℓ)
  two : Lists (p.second ℓ)
  three : Lists (p.third ℓ)
  four : Lists (p.fourth ℓ)

theorem printed : ∀ᶠ ℓ : ℕ in atTop, p.Printed ℓ := by
  have h₁ := layer_lists p.low_sphere p.den p.v_sphere
  have h₂ := (tendsto_add_atTop_nat 1).eventually
    (layer_lists p.middle_sphere Sphere.zero Sphere.zero)
  have h₃ := (tendsto_add_atTop_nat 2).eventually
    (layer_lists p.high_sphere Sphere.zero Sphere.zero)
  have h₄ := (tendsto_add_atTop_nat 2).eventually (correction_lists p.loss_sphere)
  filter_upwards [h₁,h₂,h₃,h₄] with ℓ a b c d
  exact ⟨a,b,c,d⟩

theorem Printed.lists {p : Cleared} {ℓ : ℕ} (h : p.Printed ℓ) (even : Bool) :
    Lists (fun e => (p.general even ℓ e).field) := by
  cases even
  · simp_rw [p.odd_eq]
    exact (h.one.add h.two).add h.three
  simp_rw [p.even_eq,p.odd_eq]
  exact ((h.one.add h.two).add h.three).add h.four

theorem shift (U : ScalarFamily) (even : Bool) (k ℓ e : ℕ) (x : State) :
    (p.model U even (k+ℓ) e).field x = X x^k • (p.model U even ℓ e).field x := by
  cases even <;> simp only [model,Model.field,Model.A,Model.B,Model.C,Model.correction,
    Bool.false_eq_true,ite_true,ite_false,pow_add,← rotate_factor]
  all_goals congr 1 <;> ring

end Stability.Isolation.Compiler.Cleared
