import Stability.Section04.Stack

/-! # Freshly written digits above arbitrary real tails

Taking a default digit during symbolic decoding does not certify a
display. Keep the actual unmatched pushes on each side. Every tested
pop cancels the last push, or exposes another bounded real tail. -/
noncomputable section
namespace Stability.Stack
open Angle
variable {b : ℕ} {R η x y : ℝ} {w : List ℕ} {m : Move b}

inductive Fresh (R η : ℝ) : List ℕ → ℝ → Prop where
  | nil (x : ℝ) : Fresh R η [] x
  | push {w : List ℕ} {x : ℝ} (d : ℕ) : |x| ≤ η → Fresh R η w x → Fresh R η (d::w) (Angle.push R d x)

theorem Fresh.drop (h : Fresh R η w x) (hR : R ≠ 0) (hη : η < 1/2)
    {a : ℕ} (hy : y = pop R a x) (hb : |y| ≤ η) : Fresh R η w.tail y := by
  subst y
  cases h with
  | nil => exact .nil _
  | push d h h' =>
    rw [(matched_pop hR hη h hb).2]
    exact h'

theorem Fresh.prefix {u v : List ℕ} (h : Fresh R η (u ++ v) x) (hx : |x| ≤ η) :
    ∃ y, |y| ≤ η ∧ x = encode R u y := by
  induction u generalizing x with
  | nil => exact ⟨_,hx,rfl⟩
  | cons i u ih =>
    cases h with
    | push d h h' =>
      obtain ⟨z,hz,rfl⟩ := ih h' h
      exact ⟨z,hz,rfl⟩

abbrev Memory := Bool → List ℕ

def update : Memory → Move b → Memory
  | s, .idle => s
  | s, .cross i _ d => fun j => if j = i then (s j).tail else digit d :: s j

def written (L : List (Move b)) := L.foldl update (fun _ => [])

def Sentinels (L : List (Move b)) (j : ℕ) :=
  ∃ w l r : List ℕ, w.length = j ∧ written L true = (w ++ [1]) ++ l ∧
    written L false = (w ++ [2]) ++ r

variable {u v : Bool → ℝ} {s : Memory}

theorem AtPort.fresh (h : AtPort R η m u v) (hR : R ≠ 0) (hη : η < 1/2)
    (h₀ : ∀ i, Fresh R η (s i) (u i)) : ∀ i, Fresh R η (update s m i) (v i) := by
  obtain ⟨hu,hv,h⟩ := h
  cases m with
  | idle =>
    change v = u at h
    subst v
    exact h₀
  | cross i a d =>
    intro j
    by_cases he : j = i
    · subst j
      simpa only [update,ite_true] using (h₀ i).drop hR hη h.1 (hv i)
    have e : j = (!i) := by cases i <;> cases j <;> simp_all
    simp only [update,ite_eq_right he]
    rw [e,h.2]
    exact .push _ (hu _) (h₀ _)

end Stability.Stack
