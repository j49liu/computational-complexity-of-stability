import Stability.Section03.LSAtoms

/-! Lists of elementary operations. Only the scalar coefficients depend
on the input index. Negative time reverses a generator exactly. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology ContDiff Set Stability.Pulses.Lie Real

abbrev Factor := ℕ → Time → ℝ
abbrev Family := ℕ → Time → State → State

inductive Legal : Factor → Prop
| base {u} : Laurent u → Legal u
| mul {u v} : Legal u → Legal v → Legal (fun e t => u e t * v e t)
| neg {u} : Legal u → Legal (fun e t => -u e t)

theorem legal_one : Legal 1 := by
  change Legal (fun _ _ => 1)
  simpa using Legal.base (Laurent.rat 1)

structure Letter where
  k : Kind
  α : Factor
  legal : Legal α
  n : ℕ
  ok : k = .quad → 0 < n

  fixed : n = 0 → k = .rot ∨ k = .shear ∨
    (k = .sin ∧ ∀ e t, |α e t| = ((t:ℝ)^2)⁻¹)
def Letter.op (l : Letter) (e : ℕ) (t : Time) := elementary l.k (l.α e t) l.n l.ok

def Letter.inverse (l : Letter) : Letter :=
  ⟨l.k,_,l.legal.neg,l.n,l.ok,by simpa using l.fixed⟩

def Letter.power (b : ℕ) (hb : 0 < b) (l : Letter) : Letter :=
  ⟨l.k,_,l.legal,b*l.n,(fun h => Nat.mul_pos hb (l.ok h)),
    fun h => l.fixed ((Nat.mul_eq_zero.mp h).resolve_left hb.ne')⟩

def empty : Germ :=
  ⟨Prod.snd,Prod.snd,fun _ => contDiffAt_snd,fun _ => contDiffAt_snd,
    fun _ => Eventually.of_forall (fun _ => rfl),fun _ => Eventually.of_forall (fun _ => rfl)⟩

def eval : List Letter → ℕ → Time → Germ
  | [],_,_ => empty
  | l::w,e,t => compose (l.op e t) (eval w e t)

theorem Germ.ext {p q : Germ} (h : p.run = q.run) (h' : p.undo = q.undo) : p = q := by
  cases p; cases q; congr

variable (w v : List Letter) (e : ℕ) (t : Time)

theorem eval_append : eval (w ++ v) e t = compose (eval w e t) (eval v e t) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.cons_append,eval,ih]
    rfl

def invert (w : List Letter) := w.reverse.map Letter.inverse

theorem eval_invert : eval (invert w) e t = rev (eval w e t) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [show invert (l::w) = invert w ++ [l.inverse] by simp [invert],eval_append,ih]
    apply Germ.ext
    · rfl
    · funext z
      simp only [eval,compose,Letter.op,elementary,rev,chain,Letter.inverse,empty,neg_neg]

theorem eval_power {b : ℕ} (hb : 0 < b) :
    eval (w.map (Letter.power b hb)) e t = power (eval w e t) b hb := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons,eval,ih,eval]
    apply Germ.ext <;> funext z <;>
      simp only [compose,Letter.op,Letter.power,elementary,chain,power,raise,move,pow_mul]

def Realizes (U : Family) :=
  ∃ (w : List Letter) (n : ℕ), ∀ e t, Lead (eval w e t) n (U e t)

def comm (U V : Family) : Family := fun e t => bracket (U e t) (V e t)

variable {U V : Family}

theorem Realizes.regular (h : Realizes U) (e : ℕ) (t : Time) (x : State) :
    ContDiffAt ℝ ∞ (U e t) x := by
  obtain ⟨_,_,h⟩ := h
  exact (h e t).regular x

theorem Realizes.add (h : Realizes U) (g : Realizes V) : Realizes (U + V) := by
  obtain ⟨w,a,h⟩ := h
  obtain ⟨v,b,g⟩ := g
  let t₀ : Time := ⟨1,one_pos⟩
  have ha := (h 0 t₀).pos
  have hb := (g 0 t₀).pos
  refine ⟨w.map (Letter.power b hb) ++ v.map (Letter.power a ha),a*b,fun e t => ?_⟩
  rw [eval_append,eval_power,eval_power]
  have gv := (g e t).power ha
  rw [Nat.mul_comm b a] at gv
  exact ((h e t).power hb).add gv

theorem Realizes.comm (h : Realizes U) (g : Realizes V) : Realizes (comm U V) := by
  obtain ⟨w,a,h⟩ := h
  obtain ⟨v,b,g⟩ := g
  refine ⟨(w ++ v) ++ invert (v ++ w),a+b,fun e t => ?_⟩
  rw [eval_append,eval_append,eval_invert,eval_append]
  exact (h e t).bracket (g e t)

theorem Realizes.congr (h : Realizes U) (he : ∀ e t x, U e t x = V e t x) :
    Realizes V := (show U = V by funext e t x; exact he e t x) ▸ h

theorem basic (k : Kind) {b : Factor} (hb : Legal b) :
    Realizes (fun e t x => (c * b e t) • k.field x) :=
  ⟨[⟨k,_,hb,1,by simp,by simp⟩],1,fun e t => atom_lead _ _⟩

def pull (U : Family) (A B : ℕ → Time → State → State) : Family :=
  fun e t x => fderiv ℝ (B e t) (A e t x) (U e t (A e t x))

theorem Realizes.pull (h : Realizes U) (l : Letter) (A B : ℕ → Time → State → State)
    (hA : ∀ e t ε x, (l.op e t).run (ε,x) = A e t x)
    (hB : ∀ e t ε x, (l.op e t).undo (ε,x) = B e t x)
    (hb : ∀ e t x, ContDiffAt ℝ ∞ (B e t) x) : Realizes (pull U A B) := by
  obtain ⟨w,n,h⟩ := h
  refine ⟨([l] ++ w) ++ invert [l],n,fun e t => ?_⟩
  rw [eval_append,eval_append,eval_invert]
  exact (h e t).pullback (l.op e t) _ _ (hA e t) (hB e t) (hb e t)

end Stability.Pulses.Word
