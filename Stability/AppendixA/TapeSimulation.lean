import Stability.AppendixA.StackMachine
import Stability.AppendixA.TapeModel
import Stability.AppendixA.TapeShift

/-! # Simulating a finite family of two-sided tapes

The control stores the scanned letters. Each tape uses two stacks for
the cells strictly to the left and right of the head. Moving the head
uses one read from the destination side and one write on the other.
A spare empty stack supplies the unused read in a port write. -/
namespace Stability.Logical.TapeMachine
open StackMachine
variable {I T A Q : Type} [DecidableEq I] [DecidableEq T]

abbrev Control (Q T A : Type) := Q × (T → A)
def side (I : Type) (t : T) (d : Bool) : J I T := .inr (.inl (t,d))

def decode (b : A) (r : Control Q T A) (w : J I T → List A) : State Q I T A :=
  ⟨r.1,fun t => read b (r.2 t) (fun d => w (side I t d)),fun i => w (.inl i)⟩

def action (b : A) (h : T → A) : Instruction Q I T A →
    Option (J I T × (Option A → Control Q T A × Option (J I T × A)))
  | .halt => none
  | .take i k => some (.inl i,fun x => ((k x,h),none))
  | .give i a q => some (.inr (.inr ()),fun _ => ((q,h),some (.inl i,a)))
  | .work t a d q =>
      some (side I t d,fun x => ((q,Function.update h t (x.getD b)),some (side I t (!d),a)))

def table (M : Machine Q I T A) : Table (Control Q T A) (J I T) A :=
  fun r => action M.blank r.2 (M.code r.1 r.2)

variable (M : Machine Q I T A) (r : Control Q T A) (w : J I T → List A)

theorem step_table :
    step M (decode M.blank r w) =
      (table M r).map (fun u =>
        let z := u.2 (w u.1).head?
        decode M.blank z.1 (store w u.1 z.2)) := by
  change act (decode M.blank r w) (M.code r.1 r.2) = _
  unfold table
  cases M.code r.1 r.2 with
  | halt => rfl
  | take i k =>
    simp only [action,act,Option.map_some,decode,store,Option.some.injEq,State.mk.injEq]
    refine ⟨trivial,?_,?_⟩
    · funext t
      simp [side]
    · funext j
      by_cases he : j = i <;> simp [Function.update,he]
  | give i a q =>
    simp only [action,act,Option.map_some,decode,store,Option.some.injEq,State.mk.injEq]
    refine ⟨trivial,?_,?_⟩
    · funext t
      simp [side]
    · funext j
      by_cases he : j = i <;> simp [Function.update,he]
  | work t a d q =>
    simp only [action,act,Option.map_some,decode,store,Option.some.injEq,State.mk.injEq]
    refine ⟨trivial,?_,?_⟩
    · funext u i
      by_cases e : u = t
      · subst u
        rw [Function.update_self,Function.update_self]
        unfold shift
        rw [← read_shift]
        congr 2
        funext j
        cases d <;> cases j <;> simp [side,Function.update]
      · simp [Function.update,side,e]
    · funext j
      simp [side]

theorem simulation (n : ℕ) (y : I → List A) :
    Runs M n (decode M.blank r w) y ↔
      ∃ z, Stops (table M) n r w z ∧ y = fun i => z (.inl i) := by
  induction n generalizing r w with
  | zero =>
    rw [Runs,step_table,Option.map_eq_none_iff]
    constructor
    · rintro ⟨he,hy⟩
      exact ⟨w,.halt he,hy⟩
    · rintro ⟨z,h,hz⟩
      cases h with
      | halt e => exact ⟨e,hz⟩
  | succ n ih =>
    rw [Runs,step_table]
    constructor
    · rintro ⟨s,hs,hr⟩
      cases he : table M r with
      | none => simp [he] at hs
      | some p =>
        rw [he,Option.map_some] at hs
        cases Option.some.inj hs
        obtain ⟨z,hz,hy⟩ := (ih _ _).mp hr
        exact ⟨z,.step he hz,hy⟩
    · rintro ⟨z,hz,hy⟩
      cases hz with
      | step he hh =>
        rw [he,Option.map_some]
        exact ⟨_,rfl,(ih _ _).mpr ⟨z,hh,hy⟩⟩

def start (M : Machine Q I T A) : Control Q T A := (M.start,fun _ => M.blank)

omit [DecidableEq I] [DecidableEq T] in
theorem initial_tape (x : I → List A) :
    decode M.blank (start M) (extend T x) = ⟨M.start,fun _ _ => M.blank,x⟩ := by
  change State.mk _ _ _ = _
  congr 1
  funext t i
  rcases i with (_|n)|n <;> simp [read,side,extend,start]

theorem computes_iff (x y : I → List A) (n : ℕ) :
    M.Computes x y n ↔ ∃ z, Stops (table M) n (start M) (extend T x) z ∧
      y = fun i => z (.inl i) := by
  rw [Machine.Computes,← initial_tape,simulation]

theorem word_data (o : List I) (hall : ∀ i, i ∈ o) (x : I → List A) :
    data (ports T o) (extend T x) = word ∘ extend T x := by
  funext i
  rcases i with i|i
  · simp [data,ports,hall]
  · simp [data,ports,extend,word]

end Stability.Logical.TapeMachine
