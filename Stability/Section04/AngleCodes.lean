import Mathlib

/-! # Finite stack decoding

A transfer pops the first stack and pushes the second. A finite sequence of successful reads fixes the corresponding prefix. -/
noncomputable section
namespace Stability.Angle

def push (R : ℝ) (d : ℕ) (u : ℝ) := (u + d) / R
def pop (R : ℝ) (d : ℕ) (u : ℝ) := R * u - d

variable {R u v η : ℝ} {d a : ℕ}

theorem pop_push (hR : R ≠ 0) (d : ℕ) (u : ℝ) : pop R d (push R d u) = u := by
  rw [push,pop,mul_div_cancel₀ _ hR,add_sub_cancel_right]

/-- The pop tests for distinct digits are disjoint. -/
theorem digit_unique (hη : η < 1/2)
    (hd : |pop R d u| ≤ η) (ha : |pop R a u| ≤ η) : d = a := by
  rw [abs_le,pop] at hd ha
  rcases lt_trichotomy d a with h | h | h
  · have h' : (d : ℝ) + 1 ≤ a := by exact_mod_cast h
    linarith
  · exact h
  have h' : (a : ℝ) + 1 ≤ d := by exact_mod_cast h
  linarith

theorem matched_pop (hR : R ≠ 0) (hη : η < 1/2) (hu : |u| ≤ η)
    (ha : |pop R a (push R d u)| ≤ η) : d = a ∧ pop R a (push R d u) = u := by
  have he : d = a := digit_unique hη (by rwa [pop_push hR]) ha
  exact ⟨he,he ▸ pop_push hR _ _⟩

/-- Encode a finite word above an arbitrary initial tail, top digit first. -/
def encode (R : ℝ) (w : List ℕ) (u : ℝ) := w.foldr (push R) u

theorem encode_sub (R : ℝ) (w : List ℕ) (u v : ℝ) :
    encode R w u - encode R w v = (u - v) / R ^ w.length := by
  induction w with
  | nil => simp [encode]
  | cons d w ih =>
    change push R d (encode R w u) - push R d (encode R w v) = _
    rw [push,push,← sub_div,add_sub_add_right_eq_sub,ih,List.length_cons,pow_succ,div_div]

/-- The stack tests do not require a valid infinite word as initial data.
A finite sequence of successful pops determines an exact prefix and a tail. -/
def Reads (R η : ℝ) (u : ℝ) (w : List ℕ) (v : ℝ) : Prop :=
  match w with
  | [] => u = v
  | d :: w => |pop R d u| ≤ η ∧ Reads R η (pop R d u) w v

theorem Reads.eq_encode (hR : R ≠ 0) {w : List ℕ} (h : Reads R η u w v) :
    u = encode R w v := by
  induction w generalizing u with
  | nil => exact h
  | cons d w ih =>
    rw [Reads] at h
    change u = push R d (encode R w v)
    rw [← ih h.2,push,pop,sub_add_cancel, mul_div_cancel_left₀ _ hR]

theorem Reads.deterministic {w w' : List ℕ} {v' : ℝ}
    (hη : η < 1/2) (h : Reads R η u w v) (h' : Reads R η u w' v')
    (hl : w.length = w'.length) : w = w' ∧ v = v' := by
  induction w generalizing u w' with
  | nil =>
    simp only [List.length_nil,eq_comm (a := 0),List.length_eq_zero_iff] at hl
    subst w'
    exact ⟨rfl, Eq.trans (Eq.symm h) h'⟩
  | cons d w ih =>
    cases w' with
    | nil => simp at hl
    | cons a w' =>
      rw [Reads] at h h'
      have he := digit_unique hη h.1 h'.1
      subst a
      obtain ⟨rfl,rfl⟩ := ih h.2 h'.2 (by simpa using hl)
      exact ⟨rfl,rfl⟩

/-- The common prefix cancels. The residual digit is the difference
between the two sentinel digits, one and two. -/
theorem sentinel (R : ℝ) (w : List ℕ) (u v : ℝ) :
    encode R (w ++ [1]) u - encode R (w ++ [2]) v = (u - v - 1) / R ^ (w.length+1) := by
  simp only [encode,List.foldr_append,List.foldr_cons,List.foldr_nil]
  rw [← encode,← encode,encode_sub,push,push,← sub_div]
  simp only [Nat.cast_one,Nat.cast_ofNat]
  rw [div_div,pow_succ,mul_comm R]
  congr 1
  ring

end Stability.Angle
