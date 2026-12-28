import Stability.AppendixD.Geometry.Invariant

/-!
# Physical rates of the cleared field

The entries D, U, P stand for the cancelled products D, DU and
DP + s^b DW sin p. They remain defined where the angular fractions
are singular. The optional correction changes only the last angular rate.
-/
noncomputable section
namespace Stability.Isolation.Geometry
open Plane LocalFlow Set

structure Model where
  c : ℝ
  ℓ : ℕ
  q : ℕ
  D : State → ℝ
  U : State → ℝ
  P : State → ℝ
  even : Bool

namespace Model

def correction (m : Model) (x : State) : ℝ :=
  if m.even then X x ^ 2 * s m.c x ^ m.q * x.1 0 else 0

def A (m : Model) (x : State) := X x ^ m.ℓ * (m.U x - s m.c x ^ m.q) / 2
def B (m : Model) (x : State) := X x ^ m.ℓ * m.D x / 2
def C (m : Model) (x : State) := X x ^ m.ℓ * (m.P x + m.correction x) / 2

def field (m : Model) (x : State) := rotate (m.A x) (m.B x) (m.C x) x

/-- Only pointwise conditions on the cleared coefficients are needed on
the exceptional planes and on the equal-radius cone. -/
structure Regular (m : Model) : Prop where
  pos : 0 < m.c
  power : 0 < m.q
  axes : ∀ x, Z x = 0 ∨ W x = 0 → m.D x = 0 ∧ m.U x = 0 ∧ m.P x = 0
  cone : ∀ x, s m.c x = 0 → m.U x = 0
  stop : ∀ x, 0 < Z x → 0 < W x → m.D x = 0 → s m.c x = 0 ∧ m.P x ≠ 0

variable {m : Model} {x : State} {t : ℝ} {γ : ℝ → State}

@[simp] theorem field_zero (m : Model) : m.field 0 = 0 := rotate_zero _ _ _

theorem rates (m : Model) (x : State) : ∃ A B C, m.field x = rotate A B C x :=
  ⟨m.A x,m.B x,m.C x,rfl⟩

theorem parameter (hf : LocallyLipschitz m.field) (h : Arc m.field x t γ) (ht : 0 ≤ t) :
    s m.c (γ t) = s m.c x := conserve_s _ hf m.field_zero m.rates h ht

theorem log_deriv (h : HasDerivAt γ (m.field (γ t)) t) (hx : γ t ≠ 0) :
    HasDerivAt (fun u => Real.log (X (γ u)))
      (X (γ t)^m.ℓ * (m.U (γ t) - s m.c (γ t)^m.q)) t := by
  convert! log_X_deriv (A := m.A (γ t)) (B := m.B (γ t)) (C := m.C (γ t)) h hx using 1
  unfold A
  ring

theorem divide_clock (m : Model) (hx : x ≠ 0) (hd : 0 < m.D x) :
    0 < 2*m.B x ∧
    2*m.A x/(2*m.B x) = m.U x/m.D x - s m.c x ^ m.q/m.D x ∧
    2*m.C x/(2*m.B x) = m.P x/m.D x + m.correction x/m.D x := by
  have hp := X_pos hx
  unfold A B C
  refine ⟨by positivity,?_,?_⟩ <;> field_simp

theorem cone_rates (r : m.Regular) (h : s m.c x = 0) :
    m.A x = 0 ∧ m.correction x = 0 := by
  simp [A,correction,r.cone x h,h,zero_pow r.power.ne']

theorem only_zero (r : m.Regular) (x : State) (he : m.field x = 0) : x = 0 := by
  by_contra hx
  have hp := X_pos hx
  refine rotate_ne_zero hx ?_ he
  by_cases h : Z x = 0 ∨ W x = 0
  · left
    have hc := r.pos
    simp only [A,(r.axes x h).2.1,s_axis _ h,zero_sub]
    exact ne_of_lt (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (by exact neg_neg_of_pos (by positivity))) two_pos)
  push Not at h
  have hz := (Z_nonneg x).lt_of_ne h.1.symm
  have hw := (W_nonneg x).lt_of_ne h.2.symm
  by_cases hd : m.D x = 0
  · obtain ⟨hs,hp'⟩ := r.stop x hz hw hd
    refine .inr (.inr ⟨?_,hw⟩)
    rw [C,(cone_rates r hs).2,add_zero]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne') hp') two_ne_zero
  exact .inr (.inl ⟨div_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne') hd) two_ne_zero,hz⟩)

theorem cone_radius (r : m.Regular) (hf : LocallyLipschitz m.field)
    (h : Arc m.field x t γ) (ht : 0 ≤ t) (hs : s m.c x = 0) : X (γ t) = X x := by
  have hd (u : ℝ) (hu : u ∈ uIcc 0 t) : HasDerivAt (fun v => X (γ v)) 0 u := by
    have hu' : 0 ≤ u := (uIcc_of_le ht ▸ hu : u ∈ Icc 0 t).1
    have he := (parameter hf (h.restrict hu) hu').trans hs
    have h' := X_deriv (A := m.A (γ u)) (B := m.B (γ u)) (C := m.C (γ u)) (h.solve u hu)
    simpa only [(cone_rates r he).1,mul_zero,zero_mul] using h'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) hd
    intervalIntegrable_const
  simpa [h.start,sub_eq_zero] using he.symm

end Model
end Stability.Isolation.Geometry
