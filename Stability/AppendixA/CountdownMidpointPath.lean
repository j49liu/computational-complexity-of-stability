import Stability.AppendixA.CountdownMidpoint
import Stability.Section06.PeriodSegmentWire

/-! One finite path for a whole countdown. A success records the trace
since the previous midpoint. All transfers on both sides of a cut use
the same words, including when the path comes from a chart trajectory. -/
namespace Stability.Countdown.Midpoint
open Panel Transfer Period.Routing.Chart
open Segment (WireEdge wireGraph)

variable {d : Devices} {b : ℕ}
  {f : Symbol d.m d.H ≃ Stack.Letter b}
  {x y : Sheet d.m d.H} {u v : Bool → Stack.Word b}
  {l : List (WireEdge (graph d))} {L : List (Log d.m d.H)}

private def collect : List (WireEdge (graph d)) → Log d.m d.H → List (Log d.m d.H)
  | [], _ => []
  | j::s, a => if j.success then a :: collect s [] else collect s (a ++ [j.label])

def logs (l : List (WireEdge (graph d))) := collect l []

private theorem length_collect (l : List (WireEdge (graph d))) (a : Log d.m d.H) :
    (collect l a).length = l.countP WireEdge.success := by
  induction l generalizing a with
  | nil => rfl
  | cons j s ih =>
    cases e : j.success <;> simp [collect,e,ih]

theorem logs_length (l : List (WireEdge (graph d))) :
    (logs l).length = l.countP WireEdge.success := length_collect l []

private theorem collect_epoch {a : List (WireEdge (graph d))} (ha : WireEdge.Unmarked a)
    (l : List (WireEdge (graph d))) (w : Log d.m d.H) :
    collect ((a ++ [WireEdge.final (graph d)]) ++ l) w =
      (w ++ a.map WireEdge.label) :: logs l := by
  induction a generalizing w with
  | nil =>
    simp [collect,WireEdge.final,logs]
  | cons j a ih =>
    obtain ⟨hj,ha⟩ := List.forall_mem_cons.mp ha
    rw [List.cons_append,List.cons_append,collect,ite_eq_right (by simp [hj]),ih ha]
    simp

theorem logs_epoch {a : List (WireEdge (graph d))} (ha : WireEdge.Unmarked a)
    (l : List (WireEdge (graph d))) :
    logs ((a ++ [WireEdge.final (graph d)]) ++ l) =
      (a.map WireEdge.label) :: logs l := collect_epoch ha l []

theorem Run.path (e : Run d x L y) (f : Symbol d.m d.H ≃ Stack.Letter b) :
    ∃ l, L = logs l ∧ Segment.Run (wireGraph (graph d) f)
      (graph d).start (tapeCode f x) l (graph d).start (tapeCode f y) := by
  induction e with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons he _ ih =>
    obtain ⟨a,ha,rfl,h⟩ := (Segment.wire_epoch_iff _ f).mp he
    obtain ⟨l,rfl,hl⟩ := ih
    exact ⟨_,(logs_epoch ha l).symm,h.append hl⟩

private theorem start_only {p : Circuit d.m d.H} {q r : p.Q} {a : Log d.m d.H}
    (h : Wire.Path p.edge q x a r y) (hr : r = p.start) : q = p.start ∧ x = y := by
  induction h with
  | nil => exact ⟨hr,rfl⟩
  | cons he _ _ ih =>
    obtain ⟨e,_⟩ := ih hr
    exact (p.first (e ▸ he)).elim

private theorem run_collect {q : (graph d).Q} {a : Log d.m d.H}
    (ha : Wire.Path (graph d).edge (graph d).start x a q (decodeTape f u))
    (hr : Segment.Run (wireGraph (graph d) f) q u l (graph d).start v) :
    Run d x (collect l a) (decodeTape f v) := by
  induction l generalizing q a x u with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hr.empty
    obtain ⟨_,rfl⟩ := start_only ha rfl
    exact .nil
  | cons j l ih =>
    cases hr with
    | cons hm hr =>
      rw [collect]
      split
      next hj =>
        obtain rfl := WireEdge.success_iff.mp hj
        change _ = u at hm
        subst_vars
        exact .cons (Wire.epoch_iff.mpr ha) (ih .nil hr)
      next hj =>
        have he := WireEdge.ordinary (j := j) (by simpa using hj)
        have hm' := Transfer.from_matches f hm
        exact ih (ha.append (.cons he hm' .nil)) hr

theorem of_path (hr : Segment.Run (wireGraph (graph d) f)
    (graph d).start u l (graph d).start v) :
    Run d (decodeTape f u) (logs l) (decodeTape f v) :=
  run_collect .nil hr

theorem run_iff (f : Symbol d.m d.H ≃ Stack.Letter b) :
    Run d x L y ↔ ∃ l, L = logs l ∧ Segment.Run (wireGraph (graph d) f)
      (graph d).start (tapeCode f x) l (graph d).start (tapeCode f y) := by
  refine ⟨fun e => e.path f,?_⟩
  rintro ⟨l,rfl,he⟩
  simpa only [decode_encode] using of_path he

private theorem final_or_nil (hr : Segment.Run (wireGraph (graph d) f)
    (graph d).start u l (graph d).start v) :
    l = [] ∨ ∃ k, l = k ++ [WireEdge.final (graph d)] := by
  rcases List.eq_nil_or_concat l with h|⟨k,j,he⟩
  · exact .inl h
  rw [List.concat_eq_append] at he
  subst l
  obtain ⟨_,_,_,h⟩ := hr.cut
  have hd : (graph d).start = j.dst := h.single.2.1
  cases e : j.success with
  | false =>
    have ho := WireEdge.ordinary e
    rw [← hd] at ho
    exact ((graph d).first ho).elim
  | true =>
    obtain rfl := WireEdge.success_iff.mp e
    exact .inr ⟨_,rfl⟩

private theorem collect_append (k s : List (WireEdge (graph d))) (a : Log d.m d.H) :
    collect ((k ++ [WireEdge.final (graph d)]) ++ s) a =
      collect (k ++ [WireEdge.final (graph d)]) a ++ logs s := by
  induction k generalizing a with
  | nil => rfl
  | cons j k ih =>
    rw [List.append_assoc] at ih
    cases e : j.success <;> simp [collect,e] <;> exact ih _

/-- Cutting at a midpoint preserves the complete traces on both sides. -/
theorem logs_append (hr : Segment.Run (wireGraph (graph d) f)
    (graph d).start u l (graph d).start v) (s : List (WireEdge (graph d))) :
    logs (l ++ s) = logs l ++ logs s := by
  rcases final_or_nil hr with rfl|⟨k,rfl⟩
  · rfl
  exact collect_append k s []

private theorem collect_labels (k : List (WireEdge (graph d))) (a : Log d.m d.H) :
    (collect (k ++ [WireEdge.final (graph d)]) a).flatMap (fun w => w ++ [Wire.pause none]) =
      a ++ (k ++ [WireEdge.final (graph d)]).map WireEdge.label := by
  induction k generalizing a with
  | nil => simp [collect,WireEdge.final]
  | cons j k ih =>
    cases hj : j.success with
    | false => simp [collect,hj,ih]
    | true =>
      obtain rfl := WireEdge.success_iff.mp hj
      simp [collect,ih,hj]
      rfl

theorem logs_labels (hr : Segment.Run (wireGraph (graph d) f)
    (graph d).start u l (graph d).start v) :
    (logs l).flatMap (fun w => w ++ [Wire.pause none]) = l.map WireEdge.label := by
  rcases final_or_nil hr with rfl|⟨k,rfl⟩
  · rfl
  exact collect_labels k []

end Stability.Countdown.Midpoint
