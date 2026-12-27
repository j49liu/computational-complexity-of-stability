import Plane.Orbit

/-! ## Centered moments in Theorem 10.1

A word is a monomial with repetitions. Recursing over positions accounts
for the binomial multiplicities without division by factorials. All
identities for a word of length d use only entries of lengths at most d. -/
noncomputable section
namespace Stability.Moments
open Plane Set Real
variable {ι : Type}

abbrev Data (ι : Type) := List ι → ℝ
def front (Y : Data ι) (i : ι) : Data ι := fun w => Y (i :: w)

def shift (z : ι → ℝ) (Y : Data ι) : Data ι
  | [] => Y []
  | i :: w => shift z (front Y i) w + z i * shift z Y w

/-- This is the right side of the lifted system with input u = L(Y) + x. -/
def rhs (u : ι → ℝ) (Y : Data ι) : Data ι
  | [] => 0
  | i :: w => rhs u (front Y i) w + u i * Y w - Y (i :: w)

theorem shift_add (z : ι → ℝ) (A B : Data ι) (w : List ι) :
    shift z (A+B) w = shift z A w + shift z B w := by
  induction w generalizing A B with
  | nil => rfl
  | cons i w ih =>
    rw [shift,show front (A+B) i = front A i + front B i from rfl,ih,ih,shift,shift]
    ring

theorem shift_scale (z : ι → ℝ) (r : ℝ) (A : Data ι) (w : List ι) :
    shift z (r • A) w = r * shift z A w := by
  induction w generalizing A with
  | nil => rfl
  | cons i w ih =>
    rw [shift,show front (r • A) i = r • front A i from rfl,ih,ih,shift]
    ring

theorem shift_zero (Y : Data ι) (w : List ι) : shift 0 Y w = Y w := by
  induction w generalizing Y with
  | nil => rfl
  | cons i w ih => simp [shift,ih,front]

theorem compose (z y : ι → ℝ) (Y : Data ι) (w : List ι) :
    shift z (shift y Y) w = shift (z+y) Y w := by
  induction w generalizing Y with
  | nil => rfl
  | cons i w ih =>
    have he : front (shift y Y) i = shift y (front Y i) + (y i) • shift y Y := by
      funext v
      exact shift.eq_2 y Y i v
    rw [shift,he,shift_add,shift_scale,ih,ih,shift,Pi.add_apply]
    ring

theorem inverse (x : ι → ℝ) (Y : Data ι) (w : List ι) :
    shift x (shift (-x) Y) w = Y w := by
  rw [compose,add_neg_cancel,shift_zero]

theorem rhs_zero (Y : Data ι) (w : List ι) :
    rhs 0 Y w = -(w.length:ℝ) * Y w := by
  induction w generalizing Y with
  | nil => simp [rhs]
  | cons i w ih =>
    rw [rhs,ih]
    simp [front]
    ring

theorem rhs_add (u : ι → ℝ) (A B : Data ι) (w : List ι) :
    rhs u (A+B) w = rhs u A w + rhs u B w := by
  induction w generalizing A B with
  | nil => simp [rhs]
  | cons i w ih =>
    rw [rhs,show front (A+B) i = front A i + front B i from rfl,ih,rhs,rhs]
    simp only [Pi.add_apply]
    ring

theorem rhs_scale (u : ι → ℝ) (r : ℝ) (A : Data ι) (w : List ι) :
    rhs u (r • A) w = r * rhs u A w := by
  induction w generalizing A with
  | nil => simp [rhs]
  | cons i w ih =>
    rw [rhs,show front (r • A) i = r • front A i from rfl,ih,rhs]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

/-- Differentiation of a translated moment. W allows a fixed prefix of
the word to have already been differentiated. -/
theorem shift_deriv {Y : ℝ → Data ι} {z : ℝ → ι → ℝ} {u b : ι → ℝ}
    {t : ℝ} {s : Set ℝ} (w : List ι) (W : Data ι)
    (hz : ∀ i, HasDerivWithinAt (fun r => z r i) (b i) s t)
    (hY : ∀ v : List ι, v.length ≤ w.length →
      HasDerivWithinAt (fun r => Y r v) (rhs u (Y t) v + W v) s t) :
    HasDerivWithinAt (fun r => shift (z r) (Y r) w)
      (rhs (u + b + z t) (shift (z t) (Y t)) w + shift (z t) W w) s t := by
  induction w generalizing Y W with
  | nil => simpa only [shift,rhs] using hY [] le_rfl
  | cons i w ih =>
    let W' := (u i) • Y t + (-1:ℝ) • front (Y t) i + front W i
    have h₁ := ih (Y := fun r => front (Y r) i) W' (by
      intro v hv
      have hh := hY (i::v) (by simpa using hv)
      convert hh using 1
      · rfl
      simp only [rhs,W',Pi.add_apply,Pi.smul_apply,smul_eq_mul,front]
      ring)
    have h₂ := ih (Y := Y) W (fun v hv => hY v (hv.trans (by simp)))
    have he : front (shift (z t) (Y t)) i =
        shift (z t) (front (Y t) i) + z t i • shift (z t) (Y t) := by
      funext v
      rw [front,shift]
      rfl
    simp only [shift]
    convert h₁.add ((hz i).mul h₂) using 1
    simp only [rhs,he,rhs_add,rhs_scale,W',shift_add,shift_scale,shift,Pi.add_apply]
    ring


@[simp] theorem shift_null (x : ι → ℝ) (w : List ι) : shift x 0 w = 0 := by
  simpa using shift_scale x 0 (0 : Data ι) w

def monomial (x : ι → ℝ) (w : List ι) := (w.map x).prod

def origin : Data ι
  | [] => 1
  | _::_ => 0

theorem zero_center (x : ι → ℝ) (w : List ι) :
    shift x origin w = monomial x w := by
  induction w with
  | nil => simp [shift,monomial,origin]
  | cons i w ih =>
    have he : front (origin (ι := ι)) i = 0 := by funext v; rfl
    rw [shift,he,shift_null,ih]
    simp [monomial]

theorem shift_agree {D : ℕ} {Y Z : Data ι} (x : ι → ℝ)
    (he : ∀ v : List ι, v.length ≤ D → Y v = Z v)
    (w : List ι) (hw : w.length ≤ D) : shift x Y w = shift x Z w := by
  induction w generalizing D Y Z with
  | nil => exact he _ hw
  | cons i w ih =>
    rw [shift,shift,ih (D := w.length) (Z := front Z i) _ le_rfl,ih he (by simp at hw; omega)]
    intro v hv
    exact he (i::v) (by simp at hw ⊢; omega)

/-- The lifted equations up to order D. The function L records the values
of the original linear forms along the trajectory. -/
structure Lifted (D : ℕ) (Y : ℝ → Data ι) (x L : ℝ → ι → ℝ) : Prop where
  unit : ∀ t, 0 ≤ t → Y t [] = 1
  first : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun s => x s i) (L t i) (Ici 0) t
  moments : ∀ w : List ι, w.length ≤ D → ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => Y s w) (rhs (L t + x t) (Y t) w) (Ici 0) t

variable {D : ℕ} {Y : ℝ → Data ι} {x L : ℝ → ι → ℝ}
def centered (Y : ℝ → Data ι) (x : ℝ → ι → ℝ) (w : List ι) (t : ℝ) :=
  shift (-x t) (Y t) w

theorem Lifted.centered_deriv (h : Lifted D Y x L) (w : List ι) (hw : w.length ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (centered Y x w) (-(w.length:ℝ) * centered Y x w t) (Ici 0) t := by
  have he := shift_deriv (Y := Y) (u := L t + x t) (z := fun s => -x s)
    (b := -L t) w 0 (fun i => (h.first i t ht).neg)
    (fun v hv => by simpa using h.moments v (hv.trans hw) t ht)
  rw [show L t + x t + -L t + -x t = 0 by abel,rhs_zero,shift_null,add_zero] at he
  exact he

theorem Lifted.decay (h : Lifted D Y x L) (w : List ι) (hw : w.length ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    centered Y x w t = Real.exp (-(w.length:ℝ) * t) * centered Y x w 0 := by
  let c := -(w.length:ℝ)
  have ha : ODE.Solves (fun y => c*y) (centered Y x w 0) (centered Y x w) :=
    ⟨rfl,fun _ hs => h.centered_deriv w hw hs⟩
  have hb : ODE.Solves (fun y => c*y) (centered Y x w 0)
      (fun s => Real.exp (c * s) * centered Y x w 0) := by
    refine ⟨by simp,fun s _ => ?_⟩
    have he := (((hasDerivAt_id' s).const_mul c).exp.mul_const (centered Y x w 0))
    simpa only [mul_one,mul_comm (Real.exp _),mul_assoc] using he.hasDerivWithinAt (s := Ici 0)
  have hl : ContDiff ℝ 1 (fun y : ℝ => c * y) := contDiff_const.mul contDiff_id
  exact ha.unique hb hl.locallyLipschitz ht

def OnGraph (D : ℕ) (Y : Data ι) (x : ι → ℝ) :=
  ∀ w : List ι, w.length ≤ D → Y w = monomial x w

theorem onGraph_iff (t : ℝ) : OnGraph D (Y t) (x t) ↔
    ∀ w : List ι, w.length ≤ D → centered Y x w t = origin w := by
  constructor
  · intro h w hw
    have he := shift_agree (Y := Y t) (Z := shift (x t) origin) (D := D) (-x t)
      (fun v hv => (h v hv).trans (zero_center _ v).symm) w hw
    rw [compose,neg_add_cancel,shift_zero] at he
    exact he
  intro h w hw
  have he := shift_agree (Y := shift (-x t) (Y t)) (Z := origin) (D := D) (x t) h w hw
  rwa [inverse,zero_center] at he

theorem Lifted.invariant (h : Lifted D Y x L) (h₀ : OnGraph D (Y 0) (x 0))
    {t : ℝ} (ht : 0 ≤ t) : OnGraph D (Y t) (x t) := by
  rw [onGraph_iff] at h₀ ⊢
  intro w hw
  rw [h.decay w hw ht,h₀ w hw]
  cases w <;> simp [origin]

/-- Even one return forces every centered moment of positive order to
vanish. This covers equilibria and periodic orbits simultaneously. -/
theorem Lifted.return_on_graph (h : Lifted D Y x L) {T : ℝ} (hT : 0 < T)
    (hy : ∀ w : List ι, w.length ≤ D → Y T w = Y 0 w) (hx : x T = x 0) :
    OnGraph D (Y 0) (x 0) := by
  rw [onGraph_iff]
  intro w hw
  cases w with
  | nil => exact h.unit 0 le_rfl
  | cons i w =>
    have eq := h.decay (i :: w) hw hT.le
    have he : centered Y x (i :: w) T = centered Y x (i :: w) 0 := by
      rw [centered,hx]
      exact shift_agree _ hy _ hw
    rw [he] at eq
    have hs : Real.exp (-((i::w).length:ℝ) * T) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by simp; positivity)) hT
    exact (mul_eq_zero.mp (show (Real.exp (-((i::w).length:ℝ) * T) - 1) *
        centered Y x (i::w) 0 = 0 by rw [sub_mul,one_mul,← eq,sub_self])).resolve_left
      (sub_ne_zero.mpr hs.ne)

end Stability.Moments
