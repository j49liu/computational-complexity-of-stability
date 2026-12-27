import Stability.AppendixA.WordsBound

/-! # A deterministic read and optional write in three stack steps -/
namespace Stability.Logical.StackMachine
variable {I A Q : Type}

abbrev Table (Q I A : Type) := Q → Option (I × (Option A → Q × Option (I × A)))

variable [DecidableEq I]

def store (w : I → List A) (i : I) (a : Option (I × A)) : I → List A :=
  let v := Function.update w i (w i).tail
  match a with
  | none => v
  | some (j,b) => Function.update v j (b :: v j)

inductive Stops (f : Table Q I A) : ℕ → Q → (I → List A) → (I → List A) → Prop where
  | halt {q w} : f q = none → Stops f 0 q w w
  | step {n q w z i k} : f q = some (i,k) →
      Stops f n (k (w i).head?).1 (store w i (k (w i).head?).2) z →
      Stops f (n+1) q w z

private inductive State (Q I A : Type)
  | start
  | ready (q : Q)
  | restore (i : I) (a : Option A) (p : Q × Option (I × A))
  | send (p : Q × Option (I × A))
  | stop
  deriving Fintype

private def bottom (i : I) : Option A → Cmd I (Option A) Empty
  | none => .push i none
  | some _ => .idle

private def write : Option (I × A) → Cmd I (Option A) Empty
  | none => .idle
  | some (i,a) => .push i (some a)

private inductive Edge (f : Table Q I A) (q₀ : Q) : Graph (State Q I A) I (Option A) Empty
  | enter : Edge f q₀ .start .idle (.ready q₀)
  | exit {q} (h : f q = none) : Edge f q₀ (.ready q) .idle .stop
  | read {q i k} (h : f q = some (i,k)) (a : Option A) :
      Edge f q₀ (.ready q) (.pop i a) (.restore i a (k a))
  | fix (i a p) : Edge f q₀ (.restore i a p) (bottom i a) (.send p)
  | push (p) : Edge f q₀ (.send p) (write p.2) (.ready p.1)

omit [DecidableEq I] in
private theorem branch (f : Table Q I A) (q₀ : Q) : Local (Edge f q₀) := by
  intro r c s d t e h
  cases e <;> cases h <;> try exact .inl ⟨rfl,rfl⟩
  · grind
  · grind
  · rename_i i k hi a j l b hj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hj))
    by_cases hab : a = b
    · subst b; exact .inl ⟨rfl,rfl⟩
    · exact .inr (.data i hab)

private def algorithm (f : Table Q I A) (q₀ : Q) : Algorithm (State Q I A) I (Option A) where
  edge := Edge f q₀
  start := .start
  stop := .stop
  first _ _ h := by cases h
  last _ _ h := by cases h
  branch := branch f q₀

private def memory (w : I → List A) : Mem I (Option A) Empty := (word ∘ w,[])

/-- The first two steps consume a data letter or replace a popped bottom. -/
private theorem consume (w : I → List A) (i : I) :
    ∃ x, Acts (.pop i (w i).head?) (memory w) x ∧
      Acts (bottom i (w i).head?) x (memory (Function.update w i (w i).tail)) := by
  cases hi : w i with
  | nil =>
    refine ⟨(Function.update (word ∘ w) i [],[]),?_,?_⟩
    · refine Prod.ext (funext fun j => ?_) rfl
      by_cases e : j = i
      · subst j; simp [memory,hi,word]
      · simp [memory,e]
    · refine Prod.ext (funext fun j => ?_) rfl
      by_cases e : j = i
      · subst j; simp [memory,word]
      · simp [memory,e]
  | cons a l =>
    refine ⟨memory (Function.update w i l),?_,rfl⟩
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases e : j = i
    · subst j; simp [memory,hi,word]
    · simp [memory,e]

private theorem emit (w : I → List A) (i : I) (a : Option (I × A)) :
    Acts (write a) (memory (Function.update w i (w i).tail)) (memory (store w i a)) := by
  rcases a with _|⟨j,b⟩
  · rfl
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases e : l = j
  · subst l; simp [memory,store,word]
  · simp [memory,store,e]

variable {f : Table Q I A} {q₀ q : Q}

private theorem step {i k} (h : f q = some (i,k)) (w : I → List A) :
    Run (Edge f q₀) 3 (.ready q) (memory w)
      (.ready (k (w i).head?).1) (memory (store w i (k (w i).head?).2)) := by
  obtain ⟨x,hx,hy⟩ := consume w i
  exact .cons (.read h _) hx (.cons (.fix _ _ _) hy (.cons (.push _) (emit _ _ _) .nil))

private theorem simulate {n w z} (h : Stops f n q w z) :
    Run (Edge f q₀) (3*n+1) (.ready q) (memory w) .stop (memory z) := by
  induction h with
  | halt he => exact .single (.exit he) rfl
  | step he _ ih =>
    rw [Nat.mul_succ,Nat.add_right_comm]
    exact (step he _).append ih

private theorem suffix {n m p r x y z}
    (h : Run (Edge f q₀) n p x r y) (u : Run (Edge f q₀) m p x .stop z) :
    ∃ k, m = k+n ∧ Run (Edge f q₀) k r y .stop z := by
  induction h generalizing m with
  | nil => exact ⟨m,rfl,u⟩
  | cons e a _ ih =>
    cases u with
    | nil => cases e
    | cons e' a' u =>
      rcases branch f q₀ e e' with ⟨rfl,rfl⟩ | hs
      · obtain rfl := a.det a'
        obtain ⟨k,hk,h⟩ := ih u
        exact ⟨k,by omega,h⟩
      · exact (hs.excludes a a').elim

/-- A successful run must follow the same three steps as the simulation
at every nonterminal state. -/
private theorem recover {m w y} (h : Run (Edge f q₀) m (.ready q) (memory w) .stop y) :
    ∃ n z, Stops f n q w z ∧ m = 3*n+1 ∧ y = memory z := by
  induction m using Nat.strong_induction_on generalizing q w with
  | h m ih =>
    cases he : f q with
    | none =>
      have ht : Run (Edge f q₀) 1 (.ready q) (memory w) .stop (memory w) :=
        .single (.exit he) rfl
      exact ⟨0,w,.halt he,Run.unique_end (branch f q₀) (by intro c r e; cases e) h ht⟩
    | some p =>
      obtain ⟨i,k⟩ := p
      obtain ⟨l,hl,v⟩ := suffix (step he w) h
      obtain ⟨n,z,hz,hn,hy⟩ := ih l (by omega) v
      exact ⟨n+1,z,.step he hz,by omega,hy⟩

/-- The entrance and exit each contribute one idle instruction.
The length formula also holds for every successful compiled run. -/
theorem compile [Fintype Q] [Fintype I] [Fintype A] (f : Table Q I A) (q : Q) :
    ∃ (S : Type) (_ : Fintype S) (c : Algorithm S I (Option A)),
      (∀ n w z, Stops f n q w z →
        Run c.edge (3*n+2) c.start (word ∘ w,[]) c.stop (word ∘ z,[])) ∧
      ∀ m w y, Run c.edge m c.start (word ∘ w,[]) c.stop y →
        ∃ n z, Stops f n q w z ∧ m = 3*n+2 ∧ y = (word ∘ z,[]) := by
  refine ⟨State Q I A,inferInstance,algorithm f q,?_,?_⟩
  · intro n w z h
    exact Run.cons Edge.enter rfl (simulate h)
  intro m w y h
  have he : Run (Edge f q) 1 .start (memory w) (.ready q) (memory w) := .single .enter rfl
  obtain ⟨l,hl,v⟩ := suffix he h
  obtain ⟨n,z,hz,hn,hy⟩ := recover v
  exact ⟨n,z,hz,by omega,hy⟩

end Stability.Logical.StackMachine
