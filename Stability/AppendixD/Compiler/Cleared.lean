import Stability.AppendixD.Compiler.Sphere
import Stability.AppendixD.Geometry.Periodic

/-!
# The four cancelled products in the two-angle construction

The tuple stores D, E = DP, F = DW sin p and L = DW cos(2p).
Terms involving rational angular fractions have already been multiplied
through. No division by D is used, including at the stopped clocks.
-/
noncomputable section
namespace Stability.Isolation.Compiler
open Scalar Numeric Stability.Isolation.Geometry

structure Cleared where
  c : ℕ → QCode
  b : ℕ
  M : ℕ
  r : ℕ
  q : ℕ
  D : ScalarFamily
  E : ScalarFamily
  F : ScalarFamily
  L : ScalarFamily
  code : Computable c
  den : Sphere D
  clock : Sphere E
  phase : Sphere F
  radial : Sphere L

namespace Cleared

variable (p : Cleared)

def S : ScalarFamily := fun e => s (val (p.c e))
def H : ScalarFamily := fun e x => p.S e x ^ (p.b+p.M)
def V : ScalarFamily := fun e x => p.E e x + p.S e x ^ p.b * p.F e x
def loss : ScalarFamily := fun e x => p.S e x ^ p.q
def homU : ScalarFamily := fun e x => p.S e x ^ p.b * p.L e x
def genU : ScalarFamily := fun e x =>
  p.S e x ^ p.r * (p.S e x ^ p.b * p.L e x * X x - p.H e x * p.D e x * (X x ^ 2 + p.S e x))

def model (U : ScalarFamily) (even : Bool) (ℓ e : ℕ) : Model :=
  ⟨val (p.c e),ℓ,p.q,p.D e,U e,p.V e,even⟩

def homogeneous (ℓ e : ℕ) := p.model p.homU false ℓ e
def general (even : Bool) (ℓ e : ℕ) := p.model p.genU even ℓ e

theorem parameter : Sphere p.S := Sphere.parameter p.code
theorem h_sphere : Sphere p.H := p.parameter.pow _
theorem v_sphere : Sphere p.V := p.clock.add ((p.parameter.pow _).mul p.phase)
theorem loss_sphere : Sphere p.loss := p.parameter.pow _
theorem radial_sphere : Sphere p.homU := (p.parameter.pow _).mul p.radial

/-- Conditions to be checked on the angular coefficients before choosing ℓ.
They make no assertions about trajectories, list codes or degrees. -/
structure Valid : Prop where
  pos : ∀ e, 0 < val (p.c e)
  b_pos : 0 < p.b
  q_pos : 0 < p.q
  axes : ∀ e x, Z x = 0 ∨ W x = 0 →
    p.D e x = 0 ∧ p.E e x = 0 ∧ p.F e x = 0 ∧ p.L e x = 0
  interior : ∀ e x, 0 < Z x → 0 < W x → 0 < p.S e x → 0 < p.D e x
  stop : ∀ e x, 0 < Z x → 0 < W x → p.S e x = 0 → p.D e x = 0 → p.E e x ≠ 0

/-- One stopped angle suffices. At that angle, the cancelled clock is
independent of the second argument. -/
def Stops (e : ℕ) (θ : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ t : ℝ, p.D e (point u u θ t) = 0 ∧
    p.E e (point u u θ t) = p.E e (point u u θ 0)

variable {p} {ℓ e : ℕ} {even : Bool} {U : ScalarFamily}

theorem Valid.regular (h : p.Valid)
    (ha : ∀ x, Z x = 0 ∨ W x = 0 → U e x = 0)
    (hc : ∀ x, p.S e x = 0 → U e x = 0) : (p.model U even ℓ e).Regular := by
  refine ⟨h.pos e,h.q_pos,fun x hx => ?_,hc,fun x hz hw hd => ?_⟩
  · obtain ⟨hd,he,hf,_⟩ := h.axes e x hx
    exact ⟨hd,ha x hx,by change p.V e x = 0; simp [V,he,hf]⟩
  have hn : 0 ≤ p.S e x := mul_nonneg (h.pos e).le (sq_nonneg _)
  have hs := hn.eq_or_lt.resolve_right (fun hp => (h.interior e x hz hw hp).ne' hd)
  refine ⟨hs.symm,?_⟩
  change p.V e x ≠ 0
  simpa [V,hs.symm,zero_pow h.b_pos.ne'] using h.stop e x hz hw hs.symm hd

theorem Valid.homogeneous (h : p.Valid) (ℓ e : ℕ) : (p.homogeneous ℓ e).Regular := by
  apply h.regular
  · intro x hx
    simp [homU,(h.axes e x hx).2.2.2]
  intro x hx
  simp [homU,hx,zero_pow h.b_pos.ne']

theorem Valid.general (h : p.Valid) (even : Bool) (ℓ e : ℕ) :
    (p.general even ℓ e).Regular := by
  apply h.regular
  · intro x hx
    simp [genU,(h.axes e x hx).1,(h.axes e x hx).2.2.2]
  intro x hx
  simp [genU,H,hx,zero_pow h.b_pos.ne',zero_pow (by have := h.b_pos; omega : p.b+p.M ≠ 0)]

theorem Valid.endpoint (h : p.Valid) {θ : ℝ} (hs : p.Stops e θ) :
    (p.model U even ℓ e).Endpoint θ := by
  intro u hu t
  have hz (v : ℝ) : p.S e (point u u θ v) = 0 := by rw [S,s_point _ _ _ hu.ne']; simp
  refine ⟨(hs u hu t).1,?_⟩
  change p.V e (point u u θ t) = p.V e (point u u θ 0)
  simp [V,hz,(hs u hu t).2,zero_pow h.b_pos.ne']

def witness : State := (![1,0],![2,0])

theorem witness_pos : 0 < Z witness ∧ 0 < W witness ∧ Z witness ≠ W witness := by
  norm_num [witness,Z,W]

theorem witness_ne : witness ≠ 0 := by
  intro he
  simpa [he] using witness_pos.1

theorem Valid.s_pos (h : p.Valid) (e : ℕ) : 0 < p.S e witness :=
  Geometry.s_pos (h.pos e) witness_pos.2.2

theorem Valid.d_pos (h : p.Valid) (e : ℕ) : 0 < p.D e witness :=
  h.interior e witness witness_pos.1 witness_pos.2.1 (h.s_pos e)

end Cleared
end Stability.Isolation.Compiler
