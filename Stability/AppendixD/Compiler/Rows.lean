import Stability.AppendixD.Compiler.Velocity
import Stability.AppendixD.Compiler.Continuity

/-!
# The four angular expressions share a common exponent

The extra exponent for the inward term uses the uniform lower bound for
the product of the endpoint factors.
-/
noncomputable section
namespace Stability.Isolation.Compiler
open Offsets Clock Clock.Grid Stability.Isolation.Geometry

variable {f g : Test} {p : Plan f g}

structure Rows (z : p.Choice) where
  k : ℕ
  D : ScalarFamily
  E : ScalarFamily
  F : ScalarFamily
  L : ScalarFamily
  d_poly : Sphere D
  e_poly : Sphere E
  f_poly : Sphere F
  l_poly : Sphere L
  d_eq : Represents z.code k D (Factors.D p)
  e_eq : Represents z.code k E (Factors.E p)
  f_eq : Represents z.code k F (Factors.F p)
  l_eq : Represents z.code k L (Factors.L p)
  axes : ∀ e x, Z x = 0 ∨ W x = 0 → D e x = 0 ∧ E e x = 0 ∧ F e x = 0 ∧ L e x = 0

theorem rows (z : p.Choice) : Nonempty (Rows z) := by
  obtain ⟨k,⟨D,hd,de,da⟩,⟨E,he,ee,ea⟩,⟨F,hf,fe,fa⟩,L,hl,le,la⟩ :=
    ((Factors.d_clear z).raise.and ((Factors.e_clear z).raise.and
      ((Factors.f_clear z).raise.and (Factors.l_clear z).raise))).exists
  exact ⟨⟨k,D,E,F,L,hd,he,hf,hl,de,ee,fe,le,
    fun e x h => ⟨da e x h,ea e x h,fa e x h,la e x h⟩⟩⟩

namespace Rows

def power (p : Plan f g) := 2*p.K
def target (p : Plan f g) := 2*M p.L + 8 + (p.L+2) + 4
def q (p : Plan f g) := power p + target p + 2

variable {z : p.Choice} (r : Rows z)

def table : Cleared :=
  ⟨z.code,M p.L+8,M p.L,p.L+2,q p,r.D,r.E,r.F,r.L,z.primitive.to_comp,
   r.d_poly,r.e_poly,r.f_poly,r.l_poly⟩

variable {a b t u : ℝ} {e : ℕ}

theorem interior_point (ha : 0 < a) (hb : 0 < b) (t u : ℝ) :
    0 < Z (doubledPoint a b t u) ∧ 0 < W (doubledPoint a b t u) := by
  simp only [doubledPoint,Z_point,W_point]
  constructor <;> positivity

theorem off_axes {x : State} (hx : s (z.limit e) x < z.limit e) :
    0 < Z x ∧ 0 < W x := by
  have ha : ¬(Z x = 0 ∨ W x = 0) := fun h => hx.ne (s_axis _ h)
  push Not at ha
  exact ⟨(Z_nonneg _).lt_of_ne ha.1.symm,(W_nonneg _).lt_of_ne ha.2.symm⟩

theorem d_pos (ha : 0 < a) (hb : 0 < b) (hs : 0 < s (z.limit e) (doubledPoint a b t u)) :
    0 < r.D e (doubledPoint a b t u) := by
  obtain ⟨hz,hw⟩ := interior_point ha hb t u
  have hu := s_lt (z.positive e) hz hw
  rw [r.d_eq e a b t u ha hb]
  exact mul_pos (pow_pos (mask_pos hz hw) _) (Factors.D_pos z hs hu.le t u)

theorem interior (e : ℕ) (x : State) (hz : 0 < Z x) (hw : 0 < W x)
    (hs : 0 < s (z.limit e) x) : 0 < r.D e x := by
  obtain ⟨t,u,he⟩ := point_cover x
  change doubledPoint _ _ t u = x at he
  rw [← he] at hs ⊢
  exact r.d_pos (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hw) hs

theorem phase_eq (ha : 0 < a) (hb : 0 < b) (hs : 0 < s (z.limit e) (doubledPoint a b t u))
    (hu : s (z.limit e) (doubledPoint a b t u) ≤ z.limit e) :
    r.E e (doubledPoint a b t u) = r.D e (doubledPoint a b t u) * (z.device hs hu).velocity t := by
  rw [r.e_eq e a b t u ha hb,r.d_eq e a b t u ha hb,← Plan.Choice.limit,Factors.E_eq z hs hu,mul_assoc]

theorem sin_eq (e : ℕ) (ha : 0 < a) (hb : 0 < b) (t u : ℝ) :
    r.F e (doubledPoint a b t u) = r.D e (doubledPoint a b t u) *
      (weight p.m (10^6) t * Real.sin u) := by
  rw [r.f_eq e a b t u ha hb,r.d_eq e a b t u ha hb,Factors.F_eq,mul_assoc]

theorem cos_eq (e : ℕ) (ha : 0 < a) (hb : 0 < b) (t u : ℝ) :
    r.L e (doubledPoint a b t u) = r.D e (doubledPoint a b t u) *
      (weight p.m (10^6) t * Real.cos (2*u)) := by
  rw [r.l_eq e a b t u ha hb,r.d_eq e a b t u ha hb,Factors.L_eq,mul_assoc]

end Rows
end Stability.Isolation.Compiler
