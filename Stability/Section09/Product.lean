import Stability.Section09.Pieces
import Stability.Section09.Front
import Stability.Section09.CapWitness
import Stability.Section09.DetectorWitness

/-! # Fixed choices and the polynomial field on four blocks -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Rates.Universal Tests.Data

structure Setup (N H : ℕ) where
  D : Tests.Data N H
  spec : D.Specification
  m : ℕ
  ready : D.Ready m
  M : ℚ
  K : ℕ → ℕ
  L : ℕ
  lower : 1 ≤ M
  compute : Primrec K
  witness : D.Witnesses M K L

theorem setup_exists : ∃ N H, Nonempty (Setup N H) := by
  obtain ⟨N,H,D,hD⟩ := Detector.affine_tests
  obtain ⟨m,hm⟩ := D.ready
  obtain ⟨M,K,L,hM,hK,_,_,hw⟩ := hD.witnesses
  exact ⟨N,H,⟨D,hD,m,hm,M,K,L,hM,hK,hw⟩⟩

namespace Setup
variable {N H : ℕ} (C : Setup N H)

def c := factor C.M
def β (e : ℕ) := (C.c : ℝ) / (4 * (C.K e + 2 : ℝ))

theorem pos : 0 < (C.c:ℝ) := by exact_mod_cast factor_pos C.lower

def P (e : ℝ) (x : State N H) :=
  C.D.front C.m e (first x) (piece x .y)

def G (b : ℝ) (x : State N H) :=
  C.D.drift C.m (b * second x ^ C.L) (first x) (second x) (piece x .y)

def Z (e b : ℝ) (x : State N H) : State N H :=
  assemble 0 0 (baseRate (piece x .y) (C.P e x)) (accRate (piece x .u) (C.G b x))

def R (x : State N H) := payoff C.c (piece x .y) (piece x .u)
def W (x : State N H) := speed (first x) C.m (piece x .y)

variable {x : Vec ι → State N H} {e b : Vec ι → ℝ}

theorem p_form (he : Form e) (hx : VForm x) : VForm (fun v => C.P (e v) (x v)) :=
  C.D.front_form C.ready he (first_form.comp hx) (hx.piece .y)

theorem g_form (hb : Form b) (hx : VForm x) : VForm (fun v => C.G (b v) (x v)) :=
  C.D.drift_form C.ready (hb.mul ((second_form.comp hx).pow C.L))
    (first_form.comp hx) (second_form.comp hx) (hx.piece .y)

theorem z_form (he : Form e) (hb : Form b) (hx : VForm x) :
    VForm (fun v => C.Z (e v) (b v) (x v)) := by
  apply piece_form
  intro i
  cases i
  · exact VForm.zero
  · exact VForm.zero
  · have hp := C.p_form he hx
    have hy := hx.piece .y
    have hw := hy none
    have hd := hy.drop.dot hp
    exact VForm.attach ((hw.pow 2).neg.mul hd)
      (VForm.scale hw (hp.sub (VForm.scale hd hy.drop)))
  · have hg := C.g_form hb hx
    have hu := hx.piece .u
    have hf := Form.one.add (hu none)
    have hd := hu.drop.dot hg
    exact VForm.attach (hf.neg.mul hd)
      ((VForm.scale hf hg).sub (VForm.scale hd hu.drop))

theorem r_form : Form C.R := by
  have hf : Form (ι := Four N H) (fun _ => 4/(C.c:ℝ)) := by
    simpa using Form.rat (ι := Four N H) (4/C.c)
  have hc : Form (ι := Four N H) (fun _ => (C.c:ℝ)/4) := by
    simpa using Form.rat (ι := Four N H) (C.c/4)
  exact hf.mul ((((Form.var (⟨.u,none⟩ : Four N H)).add
    (Form.two.mul ((Form.var (⟨.y,none⟩ : Four N H)).pow 2))).sub Form.one).sub hc)

theorem w_form : Form C.W :=
  first_form.mul (((Form.var (⟨.y,none⟩ : Four N H)).pow 2).pow C.m)

theorem nonnegative (v : State N H) : 0 ≤ C.W v :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)

end Setup
end Stability.Reward

