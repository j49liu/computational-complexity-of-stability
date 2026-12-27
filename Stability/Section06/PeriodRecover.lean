import Stability.Section06.PeriodInterpolate

/-! # Simultaneous recovery at all six cut types

The ten free coordinates consist of four ordinary defining functions,
two ratio parameters, the three free factors, and the plane coordinate.
All divisions in this construction have nonzero denominators on the
admissible set. Neither a radius nor the split coordinate L is inverted. -/
noncomputable section
namespace Stability.Period.Routing

inductive Coord | rp | rm | qp | qm | hp | hm | H | B | J | u
  deriving DecidableEq

instance : Fintype Coord := ⟨{.rp,.rm,.qp,.qm,.hp,.hm,.H,.B,.J,.u}, by intro i; cases i <;> simp⟩

abbrev Data := Coord → ℝ

def F (x : Data) := x .rp*x .rm
def G (x : Data) := x .qp*x .qm
def plus (x : Data) := (x .hp)^2-2
def minus (x : Data) := (x .hm)^2-2
def cut (x : Data) := plus x*minus x
def r (x : Data) := F x*x .H

def q (x : Data) := fit (plus x) (minus x) (G x)
  (x .hp*r x) (-x .hm*r x) (x .B)
def Q (x : Data) := fitD (plus x) (minus x) (G x)
  (x .hp*r x) (-x .hm*r x) (x .B)

def ratioQuot (x : Data) :=
  let a := plus x
  let b := minus x
  let c := G x
  let s := x .hp*r x
  let t := -x .hm*r x
  both a b (fitL a b c s t (x .B)*(q x+s)+(r x)^2)
    (fitR a b c s t (x .B)*(q x+t)+(r x)^2)

def targetF (x : Data) := signed (x .rp) (x .rm) ((q x)^2)
def targetG (x : Data) := signed (x .qp) (x .qm) (2*(r x)^2)

def L (x : Data) := fit ((F x)^2) ((G x)^2) (cut x) (targetF x) (targetG x) (x .J)
def J (x : Data) := fitD ((F x)^2) ((G x)^2) (cut x) (targetF x) (targetG x) (x .J)

def firstQuot (x : Data) :=
  let k := fitL ((F x)^2) ((G x)^2) (cut x) (targetF x) (targetG x) (x .J)
  sqQuot (x .rp) (x .rm) ((q x)^2) k

def secondQuot (x : Data) :=
  let k := fitR ((F x)^2) ((G x)^2) (cut x) (targetF x) (targetG x) (x .J)
  sqQuot (x .qp) (x .qm) (2*(r x)^2) k

def D (x : Data) :=
  -(ratioQuot x)*((q x)^2+2*(r x)^2)*(1+(r x)^4*(q x)^4*(x .u)^4)/J x

def plusQuot (x : Data) := firstQuot x +
  (F x)^2*(x .H)^4*(4+(4*(r x)^4-(q x)^4)*(q x)^4*(x .u)^4)

def minusQuot (x : Data) := secondQuot x +
  (G x)^2*(Q x)^4*(1-(4*(r x)^4-(q x)^4)*(r x)^4*(x .u)^4)

def y (x : Data) :=
  cancel (L x) ((G x)^2) (L x-D x) (minusQuot x)/(2*(Q x)^2)

def z (x : Data) :=
  cancel (L x) ((F x)^2) (L x+D x) (plusQuot x)/(4*(x .H)^2)

def v (x : Data) := recoverV (r x) (q x) (x .u) (y x) (z x)

structure Admissible (x : Data) : Prop where
  hF : Sep ((x .rp)^2) ((x .rm)^2)
  hG : Sep ((x .qp)^2) ((x .qm)^2)
  ratio : Sep (plus x) (minus x)
  ratiosG : Sep (cut x) (G x)
  coords : Sep ((F x)^2) ((G x)^2)
  split : Sep ((F x)^2*(G x)^2) (cut x)
  hH : x .H ≠ 0
  hQ : Q x ≠ 0
  hJ : J x ≠ 0

variable {x : Data}

theorem Admissible.q_eq (h : Admissible x) : q x = G x*Q x :=
  (fit_eq h.ratio h.ratiosG (x .hp*r x) (-x .hm*r x) (x .B)).2.2

theorem Admissible.L_eq (h : Admissible x) : L x = cut x*J x :=
  (fit_eq h.coords h.split (targetF x) (targetG x) (x .J)).2.2

theorem Admissible.ratio_eq (h : Admissible x) :
    (q x)^2-2*(r x)^2 = cut x*ratioQuot x := by
  have hp := (fit_eq h.ratio h.ratiosG (x .hp*r x) (-x .hm*r x) (x .B)).1
  have hm := (fit_eq h.ratio h.ratiosG (x .hp*r x) (-x .hm*r x) (x .B)).2.1
  unfold q at *
  apply h.ratio.both_eq
  · unfold q
    unfold plus at *
    linear_combination (fit ((x .hp)^2-2) (minus x) (G x) (x .hp*r x)
      (-x .hm*r x) (x .B) + x .hp*r x)*hp
  unfold q
  unfold minus at *
  linear_combination (fit (plus x) ((x .hm)^2-2) (G x) (x .hp*r x)
    (-x .hm*r x) (x .B) - x .hm*r x)*hm

theorem Admissible.product (h : Admissible x) :
    L x * D x = splitProduct (r x) (q x) (x .u) := by
  rw [h.L_eq,D,mul_assoc (cut x),mul_div_cancel₀ _ h.hJ]
  unfold splitProduct
  linear_combination ((q x)^2+2*(r x)^2)*(1+(r x)^4*(q x)^4*(x .u)^4)*h.ratio_eq

theorem Admissible.first_sq (h : Admissible x) :
    (L x)^2 - (q x)^4 = (F x)^2*firstQuot x := by
  have hk := (fit_eq h.coords h.split (targetF x) (targetG x) (x .J)).1
  have he := sqQuot_eq (x := (q x)^2) h.hF hk
  rw [← pow_mul] at he
  exact he

theorem Admissible.second_sq (h : Admissible x) :
    (L x)^2 - 4*(r x)^4 = (G x)^2*secondQuot x := by
  have hk := (fit_eq h.coords h.split (targetF x) (targetG x) (x .J)).2.1
  have he := sqQuot_eq (x := 2*(r x)^2) h.hG hk
  rw [show (2*(r x)^2)^2 = 4*(r x)^4 by ring] at he
  exact he

theorem Admissible.plus_eq (h : Admissible x) :
    L x * (L x + D x) = (F x)^2*plusQuot x := by
  rw [mul_add,h.product,splitProduct,plusQuot]
  have hf : (r x)^4 = (F x)^4*(x .H)^4 := mul_pow _ _ _
  linear_combination h.first_sq + (4+(4*(r x)^4-(q x)^4)*(q x)^4*(x .u)^4)*hf

theorem Admissible.minus_eq (h : Admissible x) :
    L x * (L x - D x) = (G x)^2*minusQuot x := by
  rw [mul_sub,h.product,splitProduct,minusQuot]
  have hf : (q x)^4 = (G x)^4*(Q x)^4 := by rw [h.q_eq,mul_pow]
  linear_combination h.second_sq + (1-(4*(r x)^4-(q x)^4)*(r x)^4*(x .u)^4)*hf

theorem Admissible.separated (h : Admissible x) :
    Sep (L x) ((F x)^2) ∧ Sep (L x) ((G x)^2) := by
  rcases (sep_iff _ _).mp h.split with h'|h'
  · obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h'
    exact ⟨(sep_iff _ _).mpr (.inr hf),(sep_iff _ _).mpr (.inr hg)⟩
  have hn : L x ≠ 0 := by rw [h.L_eq]; exact mul_ne_zero h' h.hJ
  exact ⟨(sep_iff _ _).mpr (.inl hn),(sep_iff _ _).mpr (.inl hn)⟩

theorem Admissible.y_eq (h : Admissible x) : L x-D x = 2*(q x)^2*y x := by
  have hn := h.hQ
  rw [cancel_eq h.separated.2 h.minus_eq,y,h.q_eq]
  field_simp

theorem Admissible.z_eq (h : Admissible x) : L x+D x = 4*(r x)^2*z x := by
  have hn := h.hH
  rw [cancel_eq h.separated.1 h.plus_eq,z,r]
  field_simp

theorem Admissible.split_eq (h : Admissible x) :
    splitLeft (r x) (q x) (y x) (z x) = L x ∧ splitRight (r x) (q x) (y x) (z x) = D x := by
  unfold splitLeft splitRight
  constructor <;> linarith [h.y_eq,h.z_eq]

theorem Admissible.pos (h : Admissible x) : 0 < 4*(r x)^4+(q x)^4 := by
  rcases (sep_iff _ _).mp h.coords with hf|hg
  · have hr : r x ≠ 0 := mul_ne_zero (show F x ≠ 0 by intro hz; simp [hz] at hf) h.hH
    positivity
  have hq : q x ≠ 0 := by rw [h.q_eq]; exact mul_ne_zero (show G x ≠ 0 by intro hz; simp [hz] at hg) h.hQ
  positivity

theorem Admissible.curves (h : Admissible x) :
    curve (x .u) (v x) (y x) ((r x)^4) ∧ curve (x .u) (v x) (z x) ((q x)^4/4) := by
  apply curves_of_split h.pos
  rw [h.split_eq.1,h.split_eq.2,h.product]

end Stability.Period.Routing
