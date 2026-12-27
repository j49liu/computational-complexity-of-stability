import Stability.AppendixA.CounterSource

/-! # Uniform numerical codes for exchange rules

Every component of a printed rule is a natural number, a Boolean,
or a finite list of Booleans. Control codes do not depend on the
type of the input program.
-/

namespace Stability.Counter.Print

abbrev Bits := List Bool
abbrev Control := ℕ × ℕ
abbrev Rule := Control × Control × Bits × Bits × Bits × Bits × Bool
abbrev TagData := ℕ × ℕ × Control × Control

variable {N : ℕ}

def state : State N → Control
  | .exec i => (0,i.elim N Fin.val)
  | .inc i => (1,i)
  | .check i => (2,i)
  | .good i => (3,i)
  | .fail => (4,0)
  | .ask => (5,0)
  | .done => (6,0)
  | .scan t => (7,t.number)

theorem state_inj : Function.Injective (state (N := N)) := by
  intro x y
  cases x <;> cases y <;> simp [state,Tag.number_inj.eq_iff,Fin.ext_iff]
  next i j => cases i <;> cases j <;> simp [Fin.ext_iff] <;> omega

def rule (r : Exchange.Rule (State N)) : Rule :=
  (state r.src,state r.dst,r.a,r.b,r.c,r.d,r.swap)

def entry (N i : ℕ) : Control := (0,if i < N then i else N)
def rawDen (p : Source) (i : ℕ) := (p.getD i (0,0)).2 % 4 + 1
def dest (p : Source) (i : ℕ) := entry p.length (p.getD i (0,0)).1

def normal (p : Source) (i : ℕ) : List Rule :=
  [((0,i),(7,4*i),[true],[false],[true],[false],false),
   ((1,i),dest p i,[],[true],[],[true],true),
   ((1,i),(7,4*i+2),[],zeros (rawDen p i),zeros (rawDen p i-1),[true],true),
   ((2,i),(7,4*i+3),[true,false],[],[true],[false],false),
   ((2,i),(7,4*p.length),[true,true],[],[true],[false],false),
   ((3,i),(1,i),[true],[],[],[false],true)]

def mark (N : ℕ) (t : TagData) : Bits :=
  true :: (zeros t.1 ++ true :: zeros (width N - (t.1+2)))

def small (t : TagData) (m : ℕ) : Rule :=
  ((7,t.1),if m % t.2.1 = 0 then t.2.2.1 else t.2.2.2,[],zeros m ++ [true],zeros m,[true],true)

def scanRules (N : ℕ) (t : TagData) : List Rule :=
  ((7,t.1),(5,0),[],zeros (width N),mark N t,[],true) ::
  ((6,0),(7,t.1),mark N t,[],zeros t.2.1,zeros (width N - t.2.1),false) ::
  (List.range (width N)).map (small t)

def special (N : ℕ) : List Rule :=
  [((4,0),(7,4*N+1),[true],[],[],[false],true),
   ((5,0),(6,0),[true],[true],[true],[true],true),
   ((5,0),(6,0),[false,true],[true],[false,true],[true],true),
   ((5,0),entry N 0,[false,false],[true],[false,true],[true],true)]

def same (i : ℕ) (q : Control) : TagData := (i,1,q,q)

def scans (p : Source) (i : ℕ) : List TagData :=
  [(4*i,rawDen p i,(1,i),(7,4*i+1)),same (4*i+1) (entry p.length (i+1)),
    same (4*i+2) (2,i),same (4*i+3) (3,i)]

def tagList (p : Source) : List TagData :=
  [same (4*p.length) (4,0),same (4*p.length+1) (6,0)] ++
    (List.range p.length).flatMap (scans p)

def rules (p : Source) : List Rule :=
  special p.length ++ (List.range p.length).flatMap (normal p) ++
    (tagList p).flatMap (scanRules p.length)

def allStates (N : ℕ) : List (State N) :=
  [.exec none,.fail,.ask,.done] ++
  (List.finRange N).flatMap (fun i => [.exec (some i),.inc i,.check i,.good i]) ++
  (tags N).map .scan

theorem state_all (x : State N) : x ∈ allStates N := by
  cases x with
  | exec i => cases i <;> simp [allStates]
  | _ => simp [allStates,tags_all]

def allControls (p : Source) : List Control :=
  [(0,p.length),(4,0),(5,0),(6,0)] ++
  (List.range p.length).flatMap (fun i => [(0,i),(1,i),(2,i),(3,i)]) ++
  (tagList p).map (fun t => (7,t.1))

theorem val_finRange (N : ℕ) : (List.finRange N).map Fin.val = List.range N := by
  apply List.ext_getElem <;> simp

theorem map_range {α : Type} (N : ℕ) (f : ℕ → α) :
    (List.range N).map f = (List.finRange N).map (fun i => f i.val) := by
  rw [← val_finRange,List.map_map]
  rfl

theorem flat_range {α : Type} (N : ℕ) (f : ℕ → List α) :
    (List.range N).flatMap f = (List.finRange N).flatMap (fun i => f i.val) := by
  rw [← val_finRange,List.flatMap_map]

theorem entry_eq (N i : ℕ) : entry N i = state (.exec (pc N i)) := by
  by_cases h : i < N <;> simp [entry,state,pc,h]

theorem rawDen_eq (p : Source) (i : Fin p.length) : rawDen p i = den (compile p) i := by
  simp [rawDen,List.getD_eq_getElem?_getD,i.isLt,den,compile]

theorem dest_eq (p : Source) (i : Fin p.length) : dest p i = state (.exec (compile p i).1) := by
  rw [dest,entry_eq]
  simp [List.getD_eq_getElem?_getD,i.isLt,compile]

def tagCode (P : Program N) : Tag N → TagData
  | .test i => (4*i.val,den P i,(1,i.val),(7,4*i.val+1))
  | .back i => same (4*i.val+1) (state (.exec (pc N (i.val+1))))
  | .more i => same (4*i.val+2) (2,i.val)
  | .ok i => same (4*i.val+3) (3,i.val)
  | .bad => same (4*N) (4,0)
  | .exit => same (4*N+1) (6,0)

theorem tags_eq (p : Source) : tagList p = (tags p.length).map (tagCode (compile p)) := by
  rw [tagList,tags,List.map_append,List.map_flatMap,flat_range]
  congr 1
  apply congrArg (fun f => (List.finRange p.length).flatMap f)
  funext i
  simp [scans,tagCode,rawDen_eq,entry_eq]

theorem controls_eq (p : Source) : allControls p = (allStates p.length).map state := by
  rw [allControls,allStates,tags_eq,flat_range,List.map_append,List.map_append,
    List.map_flatMap,List.map_map,List.map_map]
  congr 1
  · apply congrArg (fun f => (tags p.length).map f)
    funext t
    cases t <;> rfl

theorem scanRules_eq (P : Program N) (t : Tag N) :
    scanRules N (tagCode P t) =
      (Inst.save t :: .restore t :: (List.finRange (width N)).map (.short t)).map
        (fun j => rule (table P j)) := by
  rw [scanRules,map_range,List.map_cons,List.map_cons,List.map_map]
  congr 1
  · cases t <;> rfl
  congr 1
  · cases t <;> rfl
  apply congrArg (fun f => (List.finRange (width N)).map f)
  funext m
  change small (tagCode P t) m.val = rule (table P (.short t m))
  cases t with
  | test i =>
    by_cases h : m.val % den P i = 0 <;>
      simp [small,tagCode,rule,table,Tag.finish,Tag.number,state,h]
  | _ => simp [small,tagCode,same,rule,table,Tag.finish,Tag.number,state,Nat.mod_one]

theorem normal_eq (p : Source) (i : Fin p.length) :
    normal p i = [Inst.enter i,.jump i,.group i,.grow i false,.grow i true,.success i].map
      (fun j => rule (table (compile p) j)) := by
  rw [normal,dest_eq,rawDen_eq]
  rfl

theorem rules_eq (p : Source) :
    rules p = (instructions p.length).map (fun j => rule (table (compile p) j)) := by
  rw [rules,instructions,List.map_append,List.map_append,List.map_flatMap,List.map_flatMap,
    tags_eq,List.flatMap_map,flat_range]
  simp only [normal_eq,scanRules_eq,special,entry_eq]
  rfl

end Stability.Counter.Print
