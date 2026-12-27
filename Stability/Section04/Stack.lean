import Stability.Section04.AngleCodes

/-! ## The two stack coordinates in Section 4

Digit i represents the positive integer i+1. The decoder chooses a default
letter when no pop is possible. The guard makes that choice irrelevant at
every step that reads a letter, even on infinite paths. -/
noncomputable section
namespace Stability.Stack
open Angle

abbrev Letter (b : ℕ) := Fin (b+1)
abbrev Word (b : ℕ) := ℕ → Letter b
variable {b : ℕ} {R η : ℝ}

def digit (d : Letter b) := d.val + 1

def cons (d : Letter b) (w : Word b) : Word b
  | 0 => d
  | i+1 => w i

def tail (w : Word b) : Word b := fun i => w (i+1)

theorem eta_word (w : Word b) : cons (w 0) (tail w) = w := by
  funext i
  cases i <;> rfl

open Classical in
def first (R η : ℝ) (b : ℕ) (u : ℝ) : Letter b :=
  if h : ∃ d : Letter b, |pop R (digit d) u| ≤ η then h.choose else 0

theorem first_spec (hη : η < 1/2) {d : Letter b} {u : ℝ}
    (h : |pop R (digit d) u| ≤ η) : first R η b u = d := by
  have he : ∃ a : Letter b, |pop R (digit a) u| ≤ η := ⟨d,h⟩
  rw [first,dite_eq_left he]
  exact Fin.ext (Nat.succ.inj (digit_unique hη he.choose_spec h))

def decode (R η : ℝ) (b : ℕ) (u : ℝ) : Word b
  | 0 => first R η b u
  | i+1 => decode R η b (pop R (digit (first R η b u)) u) i

theorem decode_pop (hη : η < 1/2) {d : Letter b} {u : ℝ}
    (h : |pop R (digit d) u| ≤ η) :
    decode R η b u = cons d (decode R η b (pop R (digit d) u)) := by
  funext i
  cases i <;> simp only [decode,cons,first_spec hη h]

theorem decode_push (hR : R ≠ 0) (hη : η < 1/2) (d : Letter b) {u : ℝ} (hu : |u| ≤ η) :
    decode R η b (push R (digit d) u) = cons d (decode R η b u) := by
  have hp : |pop R (digit d) (push R (digit d) u)| ≤ η := by rwa [pop_push hR]
  rw [decode_pop hη hp,pop_push hR]

inductive Move (b : ℕ) where
  | idle
  | cross (side : Bool) (read write : Letter b)

def Matches (m : Move b) (x y : Bool → Word b) : Prop :=
  match m with
  | .idle => y = x
  | .cross i d a => x i = cons d (y i) ∧ y (!i) = cons a (x (!i))

def AtPort (R η : ℝ) (m : Move b) (x y : Bool → ℝ) : Prop :=
  (∀ i, |x i| ≤ η) ∧ (∀ i, |y i| ≤ η) ∧
  match m with
  | .idle => y = x
  | .cross i d a => y i = pop R (digit d) (x i) ∧ y (!i) = push R (digit a) (x (!i))

theorem AtPort.matches {x y : Bool → ℝ} {m : Move b} (hR : R ≠ 0) (hη : η < 1/2)
    (h : AtPort R η m x y) :
    Matches m (decode R η b ∘ x) (decode R η b ∘ y) := by
  obtain ⟨hx,hy,hm⟩ := h
  cases m with
  | idle => exact congrArg (fun z => decode R η b ∘ z) (show y = x from hm)
  | cross i d a =>
    simp only [Matches, Function.comp_apply]
    rw [hm.1,hm.2]
    exact ⟨decode_pop hη (hm.1 ▸ hy i),decode_push hR hη a (hx (!i))⟩

/-- One pair of initial words realizes the whole forward itinerary. -/
theorem symbolic_run (hR : R ≠ 0) (hη : η < 1/2) {m : ℕ → Move b} {x : ℕ → Bool → ℝ}
    (h : ∀ i, AtPort R η (m i) (x i) (x (i+1))) :
    ∃ w : ℕ → Bool → Word b, ∀ i, Matches (m i) (w i) (w (i+1)) :=
  ⟨fun i => decode R η b ∘ x i,fun i => (h i).matches hR hη⟩

/-- The forward embedding of honest stack data. -/
def value (R : ℝ) (w : Word b) : ℝ := ∑' i, (digit (w i) : ℝ) / R ^ (i + 1)

private theorem bound_term (hR : 1 < R) (w : Word b) (i : ℕ) :
    (digit (w i) : ℝ) / R ^ (i + 1) ≤ ((b+1:ℝ)/R) * R⁻¹ ^ i := by
  have hr : 0 < R := by linarith
  rw [inv_pow,← div_eq_mul_inv,div_div,← pow_succ']
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show digit (w i) ≤ b+1 from
    Nat.succ_le_of_lt (w i).isLt)) (by positivity)

private theorem summable (hR : 1 < R) (w : Word b) :
    Summable (fun i => (digit (w i) : ℝ) / R ^ (i + 1)) := by
  have hr : 0 < R := by linarith
  exact Summable.of_nonneg_of_le (fun i => by positivity) (bound_term hR w)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)).mul_left _)

theorem value_bound (hR : 1 < R) (w : Word b) :
    |value R w| ≤ ((b:ℝ)+1) / (R-1) := by
  have hr : 0 < R := by linarith
  have h := summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)
  rw [value,abs_of_nonneg (tsum_nonneg (fun i => by positivity))]
  refine ((summable hR w).tsum_le_tsum (bound_term hR w) (h.mul_left _)).trans ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)]
  apply le_of_eq
  have h₁ : R - 1 ≠ 0 := by linarith
  have h₂ : 1 - R⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hR).ne'
  field_simp

theorem value_cons (hR : 1 < R) (d : Letter b) (w : Word b) :
    value R (cons d w) = push R (digit d) (value R w) := by
  have hr : 0 < R := by linarith
  rw [value,(summable hR _).tsum_eq_zero_add]
  simp only [cons,zero_add,pow_one,push,value,add_div]
  rw [add_comm]
  congr 1
  rw [← tsum_div_const]
  apply tsum_congr
  intro i
  rw [div_div,pow_succ R (i+1)]

theorem decode_value (hR : 1 < R) (hη : η < 1/2)
    (hm : ((b:ℝ)+1)/(R-1) ≤ η) (w : Word b) : decode R η b (value R w) = w := by
  funext i
  induction i generalizing w with
  | zero =>
    have h := congrFun (decode_push (by linarith : R ≠ 0) hη (w 0)
      ((value_bound hR (tail w)).trans hm)) 0
    rw [← value_cons hR,eta_word] at h
    exact h
  | succ i ih =>
    have h := congrFun (decode_push (by linarith : R ≠ 0) hη (w 0)
      ((value_bound hR (tail w)).trans hm)) (i+1)
    rw [← value_cons hR,eta_word] at h
    exact h.trans (ih (tail w))

theorem Matches.port {x y : Bool → Word b} {m : Move b} (hR : 1 < R)
    (hm : ((b:ℝ)+1)/(R-1) ≤ η) (h : Matches m x y) :
    AtPort R η m (value R ∘ x) (value R ∘ y) := by
  refine ⟨fun i => (value_bound hR _).trans hm,fun i => (value_bound hR _).trans hm,?_⟩
  cases m with
  | idle => exact congrArg (fun z => value R ∘ z) (show y = x from h)
  | cross i d a =>
    simp only [Function.comp_apply]
    rw [h.1,h.2,value_cons hR,value_cons hR,pop_push (by linarith : R ≠ 0)]
    exact ⟨rfl,rfl⟩

theorem biInfinite {m : ℤ → Move b} {x : ℤ → Bool → Word b}
    (hR : 1 < R) (hm : ((b:ℝ)+1)/(R-1) ≤ η)
    (h : ∀ i, Matches (m i) (x i) (x (i+1))) :
    ∀ i, AtPort R η (m i) (value R ∘ x i) (value R ∘ x (i+1)) :=
  fun i => (h i).port hR hm

end Stability.Stack
