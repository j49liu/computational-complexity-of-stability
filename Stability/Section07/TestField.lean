import Stability.Section07.Exterior
import Stability.Section07.PatchSphere

/-! Compile a rational chart and two tests into the coefficient
arrays used by the physical construction. All four factors of the
common denominator occur with the same exponent. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology

structure Inspection where
  D : Polynomial
  Y : Polynomial
  G : Fin 3 → Polynomial
  g : Polynomial
  S : Sensor.Test
  Ψ : Sensor.Test
  scale : ℚ

theorem Grade.array {J : ℕ} {f : TestValue} {t : TopValue} (h : Grade (4*J) f t) :
    ∃ v : ℕ → Polynomial, (∀ a, 0 < a → ∀ u s, 0 < s →
      (∑ j ∈ Finset.range (4*J+1), s^j * readAt a u (v j)) = f a u s) ∧
      ∀ a, 0 < a → ∀ u, readAt a u (v (4*J)) = t a u := by
  obtain ⟨p,hp,hf,ht⟩ := h
  refine ⟨p.coeff,fun a ha u s hs => ?_,ht⟩
  rw [← hf _ ha _ _ hs,_root_.Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp)]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

namespace Inspection
open Sensor

variable (I : Inspection)

def W := weight I.D I.Y I.S I.Ψ

def vector (a : ℝ) (u : U) : U := fun i => readAt a u (I.G i)
def change (a : ℝ) (u : U) := (I.scale : ℝ) * readAt a u I.g

structure Valid : Prop where
  signs : Signs I.D I.Y I.S I.Ψ
  moves : ∀ a, 0 < a → ∃ u i, I.vector a u i ≠ 0
  fixed : ∀ a, 0 < a → ∀ u, I.vector a u = 0 → readAt a u I.g = 0

structure Compiled {J : ℕ} (P : Patch J) : Prop where
  motion : ∀ a, 0 < a → ∀ u s, 0 < s → P.motion a u s = I.W J a u s • I.vector a u
  gain : ∀ a, 0 < a → ∀ u s, 0 < s → P.gain a u s = I.W J a u s * I.change a u
  top : ∀ a, 0 < a → ∀ u i, readAt a u (P.A (4*J) i) =
    leading I.D I.Y I.S I.Ψ J a u * I.vector a u i

theorem compile : ∀ᶠ J : ℕ in atTop, ∃ P : Patch J, I.Compiled P := by
  filter_upwards [clears I.D I.Y I.S, clears I.D I.Y I.Ψ] with J h₁ h₂
  have h := clears_both I.D I.Y h₁ h₂
  choose A hv ht using fun i => (h.mul (Grade.scalar (I.G i))).array
  obtain ⟨B,hb,_⟩ := (h.mul (Grade.scalar (MvPolynomial.C I.scale * I.g))).array
  refine ⟨⟨fun j i => A i j,B⟩,fun a ha u s hs => ?_,fun a ha u s hs => ?_,
    fun a ha u i => ht i a ha u⟩
  · exact funext fun i => hv i a ha u s hs
  rw [Patch.gain,hb a ha u s hs]
  simp [W,change,readAt]

theorem positive (m e : ℕ) : 0 < val (Parameter.code m e) := by
  rw [Parameter.value]
  have := Parameter.base_pos
  positivity

theorem sound {J : ℕ} {P : Patch J} (hv : I.Valid) (h : I.Compiled P) (m : ℕ) :
    P.Sound m := by
  constructor
  · intro e
    have ha := positive m e
    obtain ⟨u,i,hi⟩ := hv.moves _ ha
    obtain ⟨v,hv⟩ := hv.signs.top J (I.G i) ha hi
    exact ⟨v,i,by rw [h.top _ ha]; exact hv⟩
  intro e u s hs hh
  have ha := positive m e
  rw [h.motion _ ha _ _ hs] at hh
  rw [h.gain _ ha _ _ hs]
  rcases smul_eq_zero.mp hh with hz|hz
  · exact mul_eq_zero_of_left hz _
  rw [change,hv.fixed _ ha _ hz,mul_zero,mul_zero]

end Inspection
end Stability.Radial.Lift
