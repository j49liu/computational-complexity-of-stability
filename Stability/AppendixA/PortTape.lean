import Stability.AppendixA.PortWalk

/-!
# Port walks on a moving binary tape

Use the scanned state and bit as a rule name. The predecessor rules at a
configuration are recognized from a three-cell window. Their numerical ranks
are used only to order the ports. The actual arrival label is the rule name,
so a crossing can be specified without reading the new three-cell window.
-/

namespace Stability.PortWalk
namespace Tape

abbrev Config (Q : Type) := Q × (ℤ → Bool)
abbrev Key (Q : Type) := Q × Bool
abbrev Window (Q : Type) := Q × (Fin 3 → Bool)

/-- The three head displacements, in increasing order. -/
def delta (d : Fin 3) : ℤ := d.val - (1 : ℤ)

theorem delta_bounds (d : Fin 3) : -1 ≤ delta d ∧ delta d ≤ 1 := by
  unfold delta
  omega

/-- The action fields are ignored when the rule is disabled. -/
structure Machine (Q : Type) where
  enabled : Key Q → Bool
  target : Key Q → Q
  write : Key Q → Bool
  move : Key Q → Fin 3

variable {Q : Type}

def key (x : Config Q) : Key Q := (x.1,x.2 0)

def view (x : Config Q) : Window Q := (x.1,fun d => x.2 (-delta d))

namespace Machine
variable (M : Machine Q)

/-- Write, then recenter by the rule displacement. -/
def applyRule (r : Key Q) (x : Config Q) : Config Q :=
  (M.target r,fun k => if k + delta (M.move r) = 0 then M.write r else
    x.2 (k + delta (M.move r)))

def run (x : Config Q) : Option (Config Q) :=
  if M.enabled (key x) then some (M.applyRule (key x) x) else none

def undo (r : Key Q) (y : Config Q) : Config Q :=
  (r.1,fun k => if k = 0 then r.2 else y.2 (k - delta (M.move r)))

def Incoming (w : Window Q) (r : Key Q) : Prop :=
  M.enabled r = true ∧ M.target r = w.1 ∧ M.write r = w.2 (M.move r)

theorem key_undo (r : Key Q) (y : Config Q) : key (M.undo r y) = r := by
  simp [key,undo]

theorem undo_apply (x : Config Q) : M.undo (key x) (M.applyRule (key x) x) = x := by
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases h : k = 0 <;> simp [undo,applyRule,h,key]

theorem apply_incoming (x : Config Q) (h : M.enabled (key x) = true) :
    M.Incoming (view (M.applyRule (key x) x)) (key x) := by
  simp [Incoming,h,applyRule,view]

theorem apply_undo {r : Key Q} {y : Config Q} (h : M.Incoming (view y) r) :
    M.applyRule r (M.undo r y) = y := by
  refine Prod.ext h.2.1 (funext fun k => ?_)
  by_cases he : k + delta (M.move r) = 0
  · have ha := h.2.2
    simp only [view] at ha
    simp [applyRule,ha,show k = -delta (M.move r) by omega]
  · simp [applyRule,he,undo]

theorem run_iff (x y : Config Q) : M.run x = some y ↔
    M.enabled (key x) = true ∧ M.applyRule (key x) x = y := by
  simp [run]

/-- No restriction on tape contents or initial control states is needed. -/
theorem closed_graph [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q] :
    IsClosed {p : Config Q × Config Q | M.run p.1 = some p.2} := by
  have he : {p : Config Q × Config Q | M.run p.1 = some p.2} =
      ⋃ r : Key Q, {p : Config Q × Config Q | key p.1 = r} ∩
        {p | M.enabled r = true} ∩ {p | M.applyRule r p.1 = p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,run_iff]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨_,⟨rfl,h⟩,k⟩
    · rintro ⟨_,⟨rfl,h⟩,k⟩
      exact ⟨h,k⟩
  rw [he]
  refine isClosed_iUnion_of_finite fun r => IsClosed.inter (IsClosed.inter
    (isClosed_eq ?_ continuous_const) (isClosed_eq continuous_const continuous_const))
    (isClosed_eq ?_ continuous_snd)
  · exact (continuous_fst.comp continuous_fst).prodMk
      ((continuous_apply 0).comp (continuous_snd.comp continuous_fst))
  · refine continuous_const.prodMk (continuous_pi fun k => ?_)
    by_cases h : k + delta (M.move r) = 0
    · simp only [h,ite_true]
      exact continuous_const
    · simp only [h,ite_false]
      exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)

variable [Fintype Q]
noncomputable section
open scoped Classical

/-- One fixed numbering for each local window. -/
def count (w : Window Q) : ℕ := Fintype.card {r // M.Incoming w r}

def number (w : Window Q) : {r // M.Incoming w r} ≃ Fin (M.count w) :=
  Fintype.equivFin _

def previous (y : Config Q) (i : ℕ) : Config Q :=
  if h : i < M.count (view y) then
    M.undo ((M.number (view y)).symm ⟨i,h⟩).val y
  else y

def index (x : Config Q) : ℕ :=
  if h : M.enabled (key x) = true then
    (M.number _ ⟨key x,M.apply_incoming x h⟩).val
  else 0

theorem index_at {x y : Config Q} (h : M.run x = some y) :
    ∃ hr : M.Incoming (view y) (key x),
      M.index x = (M.number _ ⟨key x,hr⟩).val := by
  obtain ⟨he,rfl⟩ := (M.run_iff x y).mp h
  exact ⟨M.apply_incoming x he,by simp [index,he]⟩

theorem previous_spec (y : Config Q) (i : ℕ) (h : i < M.count (view y)) :
    M.run (M.previous y i) = some y ∧ M.index (M.previous y i) = i := by
  let r := (M.number (view y)).symm ⟨i,h⟩
  have he : M.previous y i = M.undo r.val y := dite_eq_left h
  rw [he]
  have hr : M.run (M.undo r.val y) = some y := by
    rw [run_iff,key_undo]
    exact ⟨r.property.1,M.apply_undo r.property⟩
  obtain ⟨ha,hi⟩ := M.index_at hr
  refine ⟨hr,hi.trans ?_⟩
  have ht : (⟨key (M.undo r.val y),ha⟩ : {r // M.Incoming (view y) r}) = r :=
    Subtype.ext (M.key_undo _ _)
  rw [ht]
  simp [r]

theorem next_spec (x y : Config Q) (h : M.run x = some y) :
    M.index x < M.count (view y) ∧ M.previous y (M.index x) = x := by
  obtain ⟨hr,hi⟩ := M.index_at h
  rw [hi]
  refine ⟨Fin.isLt _,?_⟩
  simp only [previous,Fin.isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]
  rw [← ((M.run_iff x y).mp h).2,undo_apply]

def ports : Ports M.run where
  degree x := M.count (view x)
  child := M.previous
  index := M.index
  down := M.previous_spec
  up := M.next_spec

theorem twoSided_of_immortal {x : Config Q} (hx : Infinite M.run x) :
    ∃ y, TwoSided M.run y := by
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  exact twoSided_of_closed_graph M.closed_graph hx

theorem immortal_iff_walk : (∃ x, Infinite M.run x) ↔ ∃ p, Infinite M.ports.step p := by
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  exact M.ports.infinite_iff_walk M.closed_graph

theorem immortal_iff_twoSided : (∃ x, Infinite M.run x) ↔ ∃ p, TwoSided M.ports.step p := by
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  exact M.ports.twoSided_iff_walk M.closed_graph

/-- Use the rule name as the external port label. `none` designates the
outgoing port, including the dummy port at a halted configuration. -/
def label (w : Window Q) : ℕ → Option (Key Q)
  | 0 => none
  | i+1 => if h : i < M.count w then some ((M.number w).symm ⟨i,h⟩).val else none

def rank (w : Window Q) : Option (Key Q) → Option ℕ
  | none => some 0
  | some r => if h : M.Incoming w r then some ((M.number w ⟨r,h⟩).val+1) else none

theorem rank_label (w : Window Q) (i : ℕ) (h : i ≤ M.count w) :
    M.rank w (M.label w i) = some i := by
  cases i with
  | zero => rfl
  | succ i =>
    have hi : i < M.count w := h
    simp only [label,hi,dite_true,rank]
    rw [dite_eq_left ((M.number w).symm ⟨i,hi⟩).property]
    simp

def scanned (w : Window Q) : Key Q := (w.1,w.2 1)

omit [Fintype Q] in
theorem scanned_view (x : Config Q) : scanned (view x) = key x := by
  simp [scanned,view,key,delta]

/-- The displacement on entering this port, read from the arrival data. -/
def arrival (w : Window Q) : Option (Key Q) → ℤ
  | none => if M.enabled (scanned w) then -delta (M.move (scanned w)) else 0
  | some r => delta (M.move r)

omit [Fintype Q] in
theorem arrival_bounds (w : Window Q) (l : Option (Key Q)) :
    -1 ≤ M.arrival w l ∧ M.arrival w l ≤ 1 := by
  cases l with
  | some r => exact delta_bounds _
  | none =>
    have h := delta_bounds (M.move (scanned w))
    simp only [arrival]
    split <;> omega

/-- A valid crossing is specified by the current window and port rank.
The two cases record the new configuration, arrival label and displacement.
Undoing a rule restores the cell at the new head. Applying one updates
the cell at the old head. -/
theorem crossing {x y : Config Q} {i j : ℕ} (h : M.ports.step (x,i) = some (y,j)) :
    if hi : i < M.count (view x) then
      let r := ((M.number (view x)).symm ⟨i,hi⟩).val
      y = M.undo r x ∧ M.label (view y) j = none ∧
        M.arrival (view y) (M.label (view y) j) = -delta (M.move r)
    else
      i = M.count (view x) ∧ M.enabled (key x) = true ∧ y = M.applyRule (key x) x ∧
        M.label (view y) j = some (key x) ∧
        M.arrival (view y) (M.label (view y) j) = delta (M.move (key x)) := by
  split
  next hi =>
    rw [M.ports.step_down x i hi] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have he := ((M.number (view x)).symm ⟨i,hi⟩).property.1
    simp [ports,previous,hi,label,arrival,scanned_view,key_undo,he]
  next hi =>
    have hi' : i = M.count (view x) := by
      by_contra hn
      simp [Ports.step,ports,hi,hn] at h
    subst i
    cases e : M.run x with
    | none => simp [Ports.step,ports,e] at h
    | some w =>
      change M.ports.step (x,M.ports.degree x) = some (y,j) at h
      rw [M.ports.step_up x w e] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨he,ha⟩ := (M.run_iff _ _).mp e
      obtain ⟨hr,hi⟩ := M.index_at e
      refine ⟨rfl,he,ha.symm,?_⟩
      simp [ports,label,hi,arrival]


/-- The three updated letters in the old absolute coordinates. The
displacement gives the new cut in this window. -/
def packed (y : Config Q) (d : ℤ) : Window Q := (y.1,fun k => y.2 (-delta k - d))

private def headSlot (d : ℤ) : Fin 3 :=
  if d = 1 then 0 else if d = 0 then 1 else 2

private theorem headSlot_delta (k : Fin 3) : headSlot (-delta k) = k := by
  fin_cases k <;> decide

private def incomingIndex (w : Window Q) (r : Key Q) : ℕ :=
  if h : M.Incoming w r then (M.number w ⟨r,h⟩).val else 0

/-- Recover the old finite record. On a reversed edge the new head
identifies the rule. On a forward edge the label identifies the rule. -/
def recover (w : Window Q) (d : ℤ) (l : Option (Key Q)) : Window Q × ℕ :=
  match l with
  | none =>
    let r := (w.1,w.2 (headSlot d))
    let a : Window Q := (M.target r,fun k => if -delta k = d then M.write r else w.2 k)
    (a,M.incomingIndex a r)
  | some r =>
    let a : Window Q := (r.1,fun k => if -delta k = 0 then r.2 else w.2 k)
    (a,M.count a)

private theorem recover_down {x : Config Q} {r : Key Q} (hr : M.Incoming (view x) r) :
    let d := -delta (M.move r)
    M.recover (packed (M.undo r x) d) d none = (view x,(M.number _ ⟨r,hr⟩).val) := by
  let d := -delta (M.move r)
  let w := packed (M.undo r x) d
  have hk : (w.1,w.2 (headSlot d)) = r := by
    simp [w,packed,d,headSlot_delta,undo]
  have ha : (M.target r,fun k => if -delta k = d then M.write r else w.2 k) = view x := by
    refine Prod.ext hr.2.1 (funext fun k => ?_)
    by_cases he : -delta k = d
    · simp only [he,ite_true]
      rw [hr.2.2]
      simp only [view,he,d]
    · have hn : -delta k - d ≠ 0 := sub_ne_zero.mpr he
      simp only [he,ite_false,w,packed,undo,hn]
      simp [d,view]
  change M.recover w d none = _
  simp only [recover,hk,ha]
  simp [incomingIndex,hr]

private theorem recover_up (x : Config Q) :
    let d := delta (M.move (key x))
    M.recover (packed (M.applyRule (key x) x) d) d (some (key x)) =
      (view x,M.count (view x)) := by
  let d := delta (M.move (key x))
  let w := packed (M.applyRule (key x) x) d
  have ha : ((key x).1,fun k => if -delta k = 0 then (key x).2 else w.2 k) = view x := by
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases h : -delta k = 0
    · simp [h,key,view]
    · simp [w,packed,applyRule,d,show delta k ≠ 0 by omega,view]
  change M.recover w d (some (key x)) = _
  simp only [recover,ha]

/-- The local crossing is injective on valid input records, independently
of the uninspected tails. The displacement is part of the output record. -/
theorem recover_crossing {x y : Config Q} {i j : ℕ}
    (h : M.ports.step (x,i) = some (y,j)) :
    let l := M.label (view y) j
    let d := M.arrival (view y) l
    M.recover (packed y d) d l = (view x,i) := by
  dsimp only
  have ht := M.crossing h
  split at ht
  next hi =>
    obtain ⟨hy,hl,hd⟩ := ht
    rw [hd,hl,hy]
    simpa using M.recover_down ((M.number (view x)).symm ⟨i,hi⟩).property
  next =>
    obtain ⟨hi,_,hy,hl,hd⟩ := ht
    rw [hd,hl,hy,hi]
    exact M.recover_up x

end
end Machine
end Tape
end Stability.PortWalk
