import Stability.AppendixA.TransferRun

/-! # Exact translation between transfers and the stack guards
in Section 4

The alphabet is numbered without gaps. Every admissible itinerary on
real ports decodes to a single itinerary on the two tapes. -/
noncomputable section
namespace Stability.Transfer

variable {Q I A : Type}

def size (I A : Type) [Fintype I] [Fintype A] := Fintype.card (Letter I A) - 1

def number (I A : Type) [Fintype I] [Fintype A] : Letter I A ≃ Stack.Letter (size I A) :=
  Fintype.equivFinOfCardEq (by
    have hp : 0 < Fintype.card (Letter I A) := Fintype.card_pos_iff.mpr ⟨.left⟩
    unfold size
    omega)

variable {b : ℕ}

def decodeTape (f : Letter I A ≃ Stack.Letter b) (x : Bool → Stack.Word b) : Tape I A :=
  (f.symm ∘ x false,f.symm ∘ x true)

@[simp] theorem decode_encode (f : Letter I A ≃ Stack.Letter b) (x : Tape I A) :
    decodeTape f (tapeCode f x) = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    exact f.symm_apply_apply _

private theorem cons_code (f : Letter I A ≃ Stack.Letter b)
    (a : Letter I A) (w : Stack.Word b) :
    f.symm ∘ Stack.cons (f a) w = Stream'.cons a (f.symm ∘ w) := by
  funext i
  cases i with
  | zero => exact f.symm_apply_apply _
  | succ i => rfl

theorem from_matches (f : Letter I A ≃ Stack.Letter b) {m : Move I A}
    {x y : Bool → Stack.Word b} (h : Stack.Matches (moveCode f m) x y) :
    Acts m (decodeTape f x) (decodeTape f y) := by
  cases m with
  | idle =>
    change y = x at h
    subst y
    exact .idle
  | cross d a c =>
    cases d
    · simp only [moveCode,Stack.Matches,Bool.not_false] at h
      unfold decodeTape
      rw [h.1,h.2,cons_code,cons_code]
      exact .left
    simp only [moveCode,Stack.Matches,Bool.not_true] at h
    unfold decodeTape
    rw [h.1,h.2,cons_code,cons_code]
    exact .right

variable {R η : ℝ}

def coordinates (f : Letter I A ≃ Stack.Letter b) (R : ℝ) (x : Tape I A) :=
  Stack.value R ∘ tapeCode f x

def fromPort (f : Letter I A ≃ Stack.Letter b) (R η : ℝ) (x : Bool → ℝ) :=
  decodeTape f (Stack.decode R η b ∘ x)

theorem coordinate_left (f : Letter I A ≃ Stack.Letter b) (hR : 1 < R) (hη : η < 1/2)
    (hm : ((b:ℝ)+1)/(R-1) ≤ η) (x : Tape I A) :
    fromPort f R η (coordinates f R x) = x := by
  have e : Stack.decode R η b ∘ coordinates f R x = tapeCode f x :=
    funext fun _ => Stack.decode_value hR hη hm _
  rw [fromPort,e,decode_encode]

variable [DecidableEq I]

inductive Ports (g : Graph Q I A) (f : Letter I A ≃ Stack.Letter b) (R η : ℝ) :
    ℕ → State Q I → (Bool → ℝ) → State Q I → (Bool → ℝ) → Prop
  | nil {q x} : Ports g f R η 0 q x q x
  | cons {q c r x y n s z} (e : Edge g q c r) (h : Stack.AtPort R η (moveCode f c) x y)
      (p : Ports g f R η n r y s z) : Ports g f R η (n+1) q x s z

variable {g : Graph Q I A} {q t : State Q I} {n : ℕ}

theorem Ports.read {f : Letter I A ≃ Stack.Letter b} {x y : Bool → ℝ}
    (hR : R ≠ 0) (hη : η < 1/2) (h : Ports g f R η n q x t y) :
    Run g n q (fromPort f R η x) t (fromPort f R η y) := by
  induction h with
  | nil => exact .nil
  | cons e h _ ih => exact .cons e (from_matches f (h.matches hR hη)) ih

theorem Run.ports (f : Letter I A ≃ Stack.Letter b) {x y : Tape I A}
    (hR : 1 < R) (hm : ((b:ℝ)+1)/(R-1) ≤ η) (h : Run g n q x t y) :
    Ports g f R η n q (coordinates f R x) t (coordinates f R y) := by
  induction h with
  | nil => exact .nil
  | cons e h _ ih => exact .cons e ((h.matches f).port hR hm) ih

theorem ports_iff (f : Letter I A ≃ Stack.Letter b) {x y : Tape I A}
    (hR : 1 < R) (hη : η < 1/2) (hm : ((b:ℝ)+1)/(R-1) ≤ η) :
    Ports g f R η n q (coordinates f R x) t (coordinates f R y) ↔ Run g n q x t y := by
  refine ⟨fun h => ?_,Run.ports f hR hm⟩
  simpa only [coordinate_left f hR hη hm] using h.read (by linarith) hη

end Stability.Transfer
