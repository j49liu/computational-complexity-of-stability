import Stability.AppendixA.TransferInversionTrack

/-! # The inspected lengths on the physical display track

The measurement stops at the first non-unary letter, including a history
letter misplaced on the display track. No projection or removal of such
letters is performed by the measurement. -/
noncomputable section
namespace Stability.Unary
open Transfer Counter.Print

variable {m : ℕ} {A B C H : Type} {K : ℕ} {c : Padding.Cost}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {u v : Medium m H} {x j T n : ℕ}

def displayTrack (u : Medium m H) := contents u (some (.bank true 0))

def unaryLength : List (Option Unit ⊕ H) → ℕ
  | .inl (some _) :: l => unaryLength l + 1
  | _ => 0

theorem unaryLength_zero {w : List (Option Unit ⊕ H)} (h : w.filterMap dataLetter = [none]) :
    unaryLength w = 0 := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases a with
    | inr => rfl
    | inl a => cases a <;> first | rfl | simp [dataLetter] at h

theorem unaryLength_add (n : ℕ) (w : List (Option Unit ⊕ H)) :
    unaryLength (List.replicate n (.inl (some ())) ++ w) = unaryLength w + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,unaryLength,ih,Nat.add_assoc]

theorem display_start (hu : memory u = start m H x) :
    (displayTrack u).filterMap dataLetter = [none] := by
  change (memory u).1 (.bank true 0) = _
  rw [hu]
  rfl

theorem display_raw {p q : States A B C}
    (hu : memory u = start m H x) (hv : memory v = visible m H x j)
    (hr : Run (physical a b d) n (.base p) u (.base q) v) :
    displayTrack v = List.replicate j (.inl (some ())) ++ displayTrack u := by
  have hp : (memory v).1 (.bank true 0) =
      (unary j).map some ++ (memory u).1 (.bank true 0) := by
    rw [hu,hv,visible_value]
    rfl
  simpa [unary,displayTrack] using hr.raw_prefix (.bank true 0) ((unary j).map some) hp

def measurement (u : Medium m H) := unaryLength (displayTrack u)

theorem display_measured {p q : States A B C}
    (hu : memory u = start m H x) (hv : memory v = visible m H x j)
    (hr : Run (physical a b d) n (.base p) u (.base q) v) : measurement v = j := by
  rw [measurement,display_raw hu hv hr,unaryLength_add,
    unaryLength_zero (display_start hu),Nat.zero_add]

/-- All physical prefixes visiting either port see the prescribed count.
The displayed values occur strictly inside the run, in the stated order. -/
def Measures (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (u : Medium m H) (j T n : ℕ) :=
  let R := fun i => Run (physical a b d) i (.base (program a b d).start) u
  ∃ i s, 0 < i ∧ i < s ∧ s < n ∧
    (∀ k y, (∃ w, R k (.base first) w ∧ measurement w = y) ↔ k = i ∧ y = j) ∧
    (∀ k y, (∃ w, R k (.base second) w ∧ measurement w = y) ↔ k = s ∧ y = j+T)

theorem Observes.measures (hu : memory u = start m H x) (hr : Observes a b d x j T n u v) :
    Measures a b d u j T n := by
  obtain ⟨i,s,l,z,w,hi,hs,hl,rfl,hz,hw,ha,hb,_,he,hf⟩ := hr
  have hz' := display_measured hu hz ha
  have hw' := display_measured hu hw (ha.append hb)
  refine ⟨i,s+i,hi,by omega,by omega,?_,?_⟩
  · intro k y
    constructor
    · rintro ⟨r,hp,rfl⟩
      obtain ⟨rfl,rfl⟩ := (he _ _).mp hp
      exact ⟨rfl,hz'⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨z,ha,hz'⟩
  intro k y
  constructor
  · rintro ⟨r,hp,rfl⟩
    obtain ⟨rfl,rfl⟩ := (hf _ _).mp hp
    exact ⟨rfl,hw'⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨w,ha.append hb,hw'⟩

theorem Completes.measures (h : Interpreter a b d K c)
    (hu : memory u = start m H x) (hr : Completes a b d n u v) :
    ∃ j k z z', x = label j k z ∧ memory v = start m H (label j k z') ∧
      Measures a b d u j (Padding.clock c j k) n := by
  obtain ⟨j,k,z,z',hx,hy,ho⟩ := hr.observes h hu
  exact ⟨j,k,z,z',hx,hy,ho.measures hu⟩

theorem Cycle.measures {p q : Boundary} (h : Interpreter a b d K c)
    (hr : Cycle a b d p q n) :
    ∃ u v, Completes a b d n u v ∧ memory u = start m H (enter p) ∧
      Measures a b d u p.1 (Padding.clock c p.1 p.2.1) n := by
  obtain ⟨u,v,hc,hu,ho⟩ := hr.observes h
  exact ⟨u,v,hc,hu,ho.measures hu⟩

end Stability.Unary
