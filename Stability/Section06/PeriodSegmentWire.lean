import Stability.Section06.PeriodSegmentLift
import Stability.AppendixA.WireSuccess
import Stability.AppendixA.TransferPorts

/-! # The finite chart graph of a reversible transfer block

Edges retain the complete label, including the inspection bit.
The unique idle return carries a separate success bit. -/
namespace Stability.Period.Routing.Chart.Segment
open Transfer (Letter Tape tapeCode decodeTape moveCode)

variable {I A : Type} {b : ℕ}

/-- Both endpoints belong to the edge data. In particular an idle
success and an idle ordinary edge cannot have the same index. -/
structure WireEdge (p : Wire.Block I A) where
  src : p.Q
  label : Wire.Label I A
  success : Bool
  dst : p.Q
  valid : Wire.Edge p src label success dst

namespace WireEdge

variable {p : Wire.Block I A}

private def numberMove : Transfer.Move I A → Option (Bool × Letter I A × Letter I A)
  | .idle => none
  | .cross i x y => some (i,x,y)

private theorem numberMove_injective : Function.Injective (numberMove (I := I) (A := A)) := by
  intro x y
  cases x <;> cases y <;> simp [numberMove]

instance [Finite (Letter I A)] : Finite (WireEdge p) := by
  apply Finite.of_injective (fun j : WireEdge p =>
    (j.src, numberMove j.label.1, j.label.2, j.success, j.dst))
  rintro ⟨s,⟨a,i⟩,h,t,_⟩ ⟨s',⟨a',i'⟩,h',t',_⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,ha,rfl,rfl,rfl⟩ := he
  obtain rfl := numberMove_injective ha
  rfl

theorem finite (p : Wire.Block I A) (f : Letter I A ≃ Stack.Letter b) :
    Finite (WireEdge p) := by
  have : Finite (Letter I A) := f.finite_iff.mpr inferInstance
  infer_instance

def final (p : Wire.Block I A) : WireEdge p :=
  ⟨p.stop,Wire.pause none,true,p.start,.success⟩

theorem success_iff {j : WireEdge p} : j.success = true ↔ j = final p := by
  constructor
  · rcases j with ⟨s,c,h,t,e⟩
    change h = true → _
    rintro rfl
    obtain ⟨rfl,rfl,rfl⟩ := e.endpoints
    rfl
  rintro rfl
  rfl

def Unmarked (l : List (WireEdge p)) := ∀ j ∈ l, j.success = false

theorem unmarked_iff {l : List (WireEdge p)} : Unmarked l ↔ final p ∉ l := by
  constructor
  · exact fun h hm => Bool.noConfusion (h _ hm)
  intro h j hj
  cases he : j.success with
  | false => rfl
  | true => exact (h ((success_iff.mp he) ▸ hj)).elim

theorem ordinary {j : WireEdge p} (h : j.success = false) : p.edge j.src j.label j.dst := by
  have he := j.valid
  rw [h] at he
  exact Wire.Edge.unmarked.mp he

end WireEdge

def wireGraph (p : Wire.Block I A) (f : Letter I A ≃ Stack.Letter b) :
    Graph p.Q (WireEdge p) b where
  src := WireEdge.src
  dst := WireEdge.dst
  action := fun j => moveCode f j.label.1

variable {p : Wire.Block I A} {f : Letter I A ≃ Stack.Letter b}
    {q r : p.Q} {u v : Bool → Stack.Word b} {x y : Tape I A}
    {l : List (WireEdge p)} {w : Wire.Trace I A}

theorem wire_path (h : Run (wireGraph p f) q u l r v) (hu : WireEdge.Unmarked l) :
    Wire.Path p.edge q (decodeTape f u) (l.map WireEdge.label) r (decodeTape f v) := by
  induction h with
  | nil => exact .nil
  | @cons j u v w l k hm _ ih =>
    obtain ⟨hj,ht⟩ := List.forall_mem_cons.mp hu
    exact .cons (WireEdge.ordinary hj) (Transfer.from_matches f hm) (ih ht)

/-- Every physical path has an ordinary edge list with precisely the
original inspection labels. -/
theorem exists_run (f : Letter I A ≃ Stack.Letter b) (h : Wire.Path p.edge q x w r y) :
    ∃ l : List (WireEdge p), WireEdge.Unmarked l ∧ w = l.map WireEdge.label ∧
      Run (wireGraph p f) q (tapeCode f x) l r (tapeCode f y) := by
  induction h with
  | nil => exact ⟨[],by simp [WireEdge.Unmarked],rfl,.nil⟩
  | @cons q x c s z w r y he ha _ ih =>
    obtain ⟨l,hl,rfl,hr⟩ := ih
    exact ⟨⟨q,c,false,s,.act he⟩::l,List.forall_mem_cons.mpr ⟨rfl,hl⟩,rfl,
      Run.cons (g := wireGraph p f) (j := ⟨q,c,false,s,.act he⟩) (v := tapeCode f z)
        (ha.matches f) hr⟩

theorem Run.append {V J : Type} {g : Graph V J b} {i j k : V}
    {z : Bool → Stack.Word b} {l m : List J}
    (h : Run g i u l j v) (hm : Run g j v m k z) : Run g i u (l ++ m) k z := by
  induction h with
  | nil => exact hm
  | cons he _ ih => exact .cons he (ih hm)

theorem Run.cut {V J : Type} {g : Graph V J b} {i k : V} {l m : List J}
    (h : Run g i u (l ++ m) k v) :
    ∃ j z, Run g i u l j z ∧ Run g j z m k v := by
  induction l generalizing i u with
  | nil => exact ⟨_,_,.nil,h⟩
  | cons a l ih =>
    rw [List.cons_append] at h
    cases h with
    | cons he hr =>
      obtain ⟨j,z,hl,hm⟩ := ih hr
      exact ⟨_,_,.cons he hl,hm⟩

theorem Run.empty {V J : Type} {g : Graph V J b} {i k : V}
    (h : Run g i u [] k v) : i = k ∧ u = v := by cases h; exact ⟨rfl,rfl⟩

theorem Run.single {V J : Type} {g : Graph V J b} {i k : V} {j : J}
    (h : Run g i u [j] k v) : i = g.src j ∧ k = g.dst j ∧ Stack.Matches (g.action j) u v := by
  cases h with
  | cons hm ht =>
    obtain ⟨rfl,rfl⟩ := ht.empty
    exact ⟨rfl,rfl,hm⟩

theorem wire_epoch
    (h : Run (wireGraph p f) p.start u (l ++ [WireEdge.final p]) p.start v)
    (hu : WireEdge.Unmarked l) :
    Wire.Epoch p (decodeTape f u) (l.map WireEdge.label) (decodeTape f v) := by
  obtain ⟨s,z,hl,hs⟩ := h.cut
  rw [Wire.epoch_iff]
  obtain ⟨rfl,_,hm⟩ := hs.single
  change v = z at hm
  rw [hm]
  exact wire_path hl hu

theorem wire_epoch_iff (p : Wire.Block I A) (f : Letter I A ≃ Stack.Letter b) :
    Wire.Epoch p x w y ↔ ∃ l : List (WireEdge p), WireEdge.Unmarked l ∧
      w = l.map WireEdge.label ∧
      Run (wireGraph p f) p.start (tapeCode f x) (l ++ [WireEdge.final p])
        p.start (tapeCode f y) := by
  constructor
  · intro he
    obtain ⟨l,hl,hc,hr⟩ := exists_run f (Wire.epoch_iff.mp he)
    exact ⟨l,hl,hc,hr.append (Run.cons (g := wireGraph p f) (j := WireEdge.final p)
      (v := tapeCode f y) rfl .nil)⟩
  rintro ⟨l,hl,rfl,hr⟩
  simpa only [Transfer.decode_encode] using wire_epoch hr hl

end Stability.Period.Routing.Chart.Segment
