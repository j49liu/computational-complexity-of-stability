import Stability.Section06.PeriodSegmentWire

/-! # The wire graph satisfies the geometric port rules

Each branch reads distinct digits and each merge writes distinct
digits. The argument includes the idle success edge. -/
namespace Stability.Period.Routing.Chart.Segment
open Transfer (Letter tapeCode decodeTape moveCode)

variable {I A : Type} {b : ℕ} {p : Wire.Block I A}

theorem tape_decode (f : Letter I A ≃ Stack.Letter b) (u : Bool → Stack.Word b) :
    tapeCode f (decodeTape f u) = u := by
  funext i j
  cases i <;> exact f.apply_symm_apply _

theorem wire_path_iff (f : Letter I A ≃ Stack.Letter b)
    {q r : p.Q} {u v : Bool → Stack.Word b} {w : Wire.Trace I A} :
    Wire.Path p.edge q (decodeTape f u) w r (decodeTape f v) ↔
      ∃ l : List (WireEdge p), WireEdge.Unmarked l ∧ w = l.map WireEdge.label ∧
        Run (wireGraph p f) q u l r v := by
  constructor
  · intro h
    simpa only [tape_decode] using exists_run (p := p) f h
  rintro ⟨l,hl,rfl,hr⟩
  exact wire_path hr hl

theorem wire_epoch_decoded_iff (p : Wire.Block I A) (f : Letter I A ≃ Stack.Letter b)
    {u v : Bool → Stack.Word b} {w : Wire.Trace I A} :
    Wire.Epoch p (decodeTape f u) w (decodeTape f v) ↔
      ∃ l : List (WireEdge p), WireEdge.Unmarked l ∧ w = l.map WireEdge.label ∧
        Run (wireGraph p f) p.start u (l ++ [WireEdge.final p]) p.start v := by
  rw [wire_epoch_iff p f,tape_decode,tape_decode]

theorem wire_actions (f : Letter I A ≃ Stack.Letter b) (l : List (WireEdge p)) :
    l.map (wireGraph p f).action =
      (l.map WireEdge.label).map (fun c => moveCode f c.1) := by
  rw [List.map_map]
  rfl

variable {R η : ℝ} {j k : WireEdge p}

private theorem disjoint_moves (f : Letter I A ≃ Stack.Letter b) (hη : η < 1/2)
    {m n : Transfer.Move I A} (h : Transfer.Separate m n) :
    Disjoint (closure (port R η (moveCode f m))) (closure (port R η (moveCode f n))) := by
  cases h with
  | read hn => exact separate hη (f.injective.ne hn) _ _ _

private theorem backward (f : Letter I A ≃ Stack.Letter b) (m : Transfer.Move I A) :
    reverse (moveCode f m) = moveCode f (Transfer.reverse m) := by cases m <;> rfl

theorem wire_exits (f : Letter I A ≃ Stack.Letter b) (hη : η < 1/2)
    (he : j.src = k.src) (hne : j ≠ k) :
    Disjoint (closure (port R η ((wireGraph p f).action j)))
      (closure (port R η ((wireGraph p f).action k))) := by
  have hj := j.valid
  rw [he] at hj
  rcases hj.split k.valid with ⟨hl,hb,hd⟩|h
  · apply (hne _).elim
    cases j
    cases k
    rw [WireEdge.mk.injEq]
    exact ⟨he,hl,hb,hd⟩
  exact disjoint_moves f hη h

theorem wire_entrances (f : Letter I A ≃ Stack.Letter b) (hη : η < 1/2) (hR : 1 < R)
    (he : j.dst = k.dst) (hne : j ≠ k) :
    Disjoint (closure (act R ((wireGraph p f).action j) '' port R η ((wireGraph p f).action j)))
      (closure (act R ((wireGraph p f).action k) '' port R η ((wireGraph p f).action k))) := by
  have hj := j.valid
  rw [he] at hj
  rcases hj.join k.valid with ⟨hl,hb,hs⟩|h
  · apply (hne _).elim
    cases j
    cases k
    rw [WireEdge.mk.injEq]
    exact ⟨hs,hl,hb,he⟩
  rw [arrival hR,arrival hR]
  simp only [wireGraph,backward]
  exact disjoint_moves f hη h

end Stability.Period.Routing.Chart.Segment
