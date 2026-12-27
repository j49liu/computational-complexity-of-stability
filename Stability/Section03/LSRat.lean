import Stability.Section03.LSClock

/-! Rational expressions on the lifted chart. The parameter is an
additional indeterminate, so the witnesses are fixed polynomials over ℚ. -/
noncomputable section
namespace Stability.Pulses.Word
open Real Stability.Pulses.Lie

inductive Coordinate
  | input | z₁ | z₂ | w₁ | w₂
  deriving DecidableEq

open Coordinate

abbrev Point := Coordinate → ℝ
abbrev Formula := MvPolynomial Coordinate ℚ

def zSq (p : Point) := p z₁ ^ 2 + p z₂ ^ 2
def wSq (p : Point) := p w₁ ^ 2 + p w₂ ^ 2

structure Chart where
  e : ℕ
  t : Time
  x : State
  θ : ℝ
  pt : Point
  parameter : pt input = e
  time : zSq pt = (t.val)⁻¹
  radius : wSq pt = x.1
  pos : 0 < x.1
  clock_cos : cos θ = (pt z₁ ^ 2 - pt z₂ ^ 2) / zSq pt
  clock_sin : sin θ = 2 * pt z₁ * pt z₂ / zSq pt
  phase_cos : cos x.2 = (pt w₁ ^ 2 - pt w₂ ^ 2) / wSq pt
  phase_sin : sin x.2 = 2 * pt w₁ * pt w₂ / wSq pt

def value (p : Point) : Formula →+* ℝ := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) p

@[simp] theorem value_coord (p : Point) (i : Coordinate) :
    value p (.X i) = p i := by simp [value]

@[simp] theorem value_rat (p : Point) (a : ℚ) :
    value p (.C a) = a := by simp [value]

def Fraction (f : Chart → ℝ) :=
  ∃ P Q : Formula, ∀ r : Chart, 0 < value r.pt Q ∧ value r.pt P = f r * value r.pt Q

namespace Fraction

variable {f g : Chart → ℝ}

theorem poly (P : Formula) : Fraction (fun r => value r.pt P) :=
  ⟨P,1,fun _ => by simp⟩

theorem rat (a : ℚ) : Fraction (fun _ => (a:ℝ)) := by
  simpa using poly (.C a)

theorem coord (i : Coordinate) : Fraction (fun r => r.pt i) := by
  simpa using poly (.X i)

theorem one : Fraction (fun _ => (1:ℝ)) := by simpa using rat 1
theorem two : Fraction (fun _ => (2:ℝ)) := by simpa using rat 2
theorem zero : Fraction (fun _ => (0:ℝ)) := by simpa using rat 0

theorem congr (h : Fraction f) (he : ∀ r, f r = g r) : Fraction g := funext he ▸ h

theorem mul (h : Fraction f) (h' : Fraction g) : Fraction (fun r => f r * g r) := by
  obtain ⟨P,Q,h⟩ := h
  obtain ⟨U,V,h'⟩ := h'
  refine ⟨P*U,Q*V,fun r => ?_⟩
  simp only [map_mul,(h r).2,(h' r).2]
  exact ⟨mul_pos (h r).1 (h' r).1,by ring⟩

theorem add (h : Fraction f) (h' : Fraction g) : Fraction (fun r => f r + g r) := by
  obtain ⟨P,Q,h⟩ := h
  obtain ⟨U,V,h'⟩ := h'
  refine ⟨P*V+U*Q,Q*V,fun r => ?_⟩
  simp only [map_mul,map_add,(h r).2,(h' r).2]
  exact ⟨mul_pos (h r).1 (h' r).1,by ring⟩

theorem neg (h : Fraction f) : Fraction (fun r => -f r) := by
  obtain ⟨P,Q,h⟩ := h
  refine ⟨-P,Q,fun r => ⟨(h r).1,?_⟩⟩
  rw [map_neg,(h r).2,neg_mul]

theorem sub (h : Fraction f) (h' : Fraction g) : Fraction (fun r => f r - g r) :=
  (h.add h'.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem pow (h : Fraction f) (n : ℕ) : Fraction (fun r => f r ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem inv (h : Fraction f) (hp : ∀ r, 0 < f r) : Fraction (fun r => (f r)⁻¹) := by
  obtain ⟨P,Q,h⟩ := h
  refine ⟨Q,P,fun r => ?_⟩
  rw [(h r).2,inv_mul_cancel_left₀ (hp r).ne']
  exact ⟨mul_pos (hp r) (h r).1,rfl⟩

theorem div (h : Fraction f) (h' : Fraction g) (hp : ∀ r, 0 < g r) :
    Fraction (fun r => f r / g r) := by
  simp only [div_eq_mul_inv]
  exact h.mul (h'.inv hp)

theorem sum {ι : Type} [Fintype ι] {f : ι → Chart → ℝ} (h : ∀ i, Fraction (f i)) :
    Fraction (fun r => ∑ i, f i r) := by
  classical
  suffices ∀ S : Finset ι, Fraction (fun r => ∑ i ∈ S, f i r) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert a S ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem Z : Fraction (fun r => zSq r.pt) := ((coord z₁).pow 2).add ((coord z₂).pow 2)
theorem W : Fraction (fun r => wSq r.pt) := ((coord w₁).pow 2).add ((coord w₂).pow 2)

theorem Zpos (r : Chart) : 0 < zSq r.pt := by rw [r.time]; exact inv_pos.mpr r.t.property
theorem Wpos (r : Chart) : 0 < wSq r.pt := by rw [r.radius]; exact r.pos

theorem clock : Fraction (fun r => (r.t:ℝ)) :=
  (Z.inv Zpos).congr (fun r => by rw [r.time,inv_inv])
theorem parameter : Fraction (fun r => (r.e:ℝ)) := (coord input).congr Chart.parameter
theorem radius : Fraction (fun r => r.x.1) := W.congr Chart.radius

theorem cθ : Fraction (fun r => cos r.θ) :=
  ((((coord z₁).pow 2).sub ((coord z₂).pow 2)).div Z Zpos).congr
    (fun r => r.clock_cos.symm)
theorem sθ : Fraction (fun r => sin r.θ) :=
  (((two.mul (coord z₁)).mul (coord z₂)).div Z Zpos).congr
    (fun r => r.clock_sin.symm)
theorem cφ : Fraction (fun r => cos r.x.2) :=
  ((((coord w₁).pow 2).sub ((coord w₂).pow 2)).div W Wpos).congr
    (fun r => r.phase_cos.symm)
theorem sφ : Fraction (fun r => sin r.x.2) :=
  (((two.mul (coord w₁)).mul (coord w₂)).div W Wpos).congr
    (fun r => r.phase_sin.symm)

end Fraction
end Stability.Pulses.Word
