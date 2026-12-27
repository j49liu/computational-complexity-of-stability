import Stability.AppendixA.UnaryReversible
import Stability.AppendixA.CounterHeader

/-! # One unary word for a packed port update

Both indices are explicit. The output keeps them unchanged, and a
canonical decoder rejects unused code numbers. A primitive recursive
sum bounds both words for every successful update of one table. -/
namespace Stability.Unary
open Counter.Print Counter.Print.Ordered Encodable

abbrev Job := ℕ × ℕ × Data
abbrev Printer := Padding.Printer
abbrev Operation := Table → Data → Option Data

def writeCode {A : Type} [Primcodable A] (a : A) := encode a
def readCode (A : Type) [Primcodable A] := decode₂ A

@[simp] theorem read_write {A : Type} [Primcodable A] (a : A) :
    readCode A (writeCode a) = some a := decode₂_encode a

theorem read_iff {A : Type} [Primcodable A] {a : A} {k : ℕ} :
    readCode A k = some a ↔ writeCode a = k := decode₂_eq_some

theorem write_inj {A : Type} [Primcodable A] : Function.Injective (writeCode (A := A)) :=
  Encodable.encode_injective

def label (j n : ℕ) (z : Data) := writeCode ((j,n,z) : Job)

def dispatch (p : Printer) (op : Operation) (x : ℕ) : Option ℕ :=
  (readCode Job x).bind fun z => (op (p z.1 z.2.1) z.2.2).map (label z.1 z.2.1)

def index (x : ℕ) := ((readCode Job x).getD default).1
def scale (x : ℕ) := index x + ((readCode Job x).getD default).2.1

@[simp] theorem index_label (j n : ℕ) (z : Data) : index (label j n z) = j := by
  simp [index,label]

@[simp] theorem scale_label (j n : ℕ) (z : Data) : scale (label j n z) = j+n := by
  simp [scale,label,index]

theorem index_pr : Primrec index :=
  Primrec.fst.comp (Primrec.option_getD.comp .decode₂ (.const default))

theorem scale_pr : Primrec scale :=
  Primrec.nat_add.comp index_pr (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.option_getD.comp .decode₂ (.const default))))

variable {p : Printer} {op : Operation} {x y : ℕ}

theorem dispatch_iff : dispatch p op x = some y ↔
    ∃ j n u v, x = label j n u ∧ y = label j n v ∧ op (p j n) u = some v := by
  simp only [dispatch,Option.bind_eq_some_iff,Option.map_eq_some_iff,read_iff]
  constructor
  · rintro ⟨⟨j,n,u⟩,hx,v,hv,hy⟩
    exact ⟨j,n,u,v,hx.symm,hy.symm,hv⟩
  rintro ⟨j,n,u,v,rfl,rfl,hv⟩
  exact ⟨(j,n,u),rfl,v,hv,rfl⟩

theorem dispatch_at (p : Printer) (op : Operation) (j n : ℕ) (u v : Data) :
    dispatch p op (label j n u) = some (label j n v) ↔ op (p j n) u = some v := by
  simp [dispatch,label,Option.map_eq_some_iff,write_inj.eq_iff]

theorem dispatch_pr (hp : Primrec₂ p) (ho : Primrec₂ op) : Primrec (dispatch p op) := by
  have hj : Primrec (fun z : ℕ × Job => z.2.1) := Primrec.fst.comp .snd
  have hn : Primrec (fun z : ℕ × Job => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hu : Primrec (fun z : ℕ × Job => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have hm : Primrec (fun z : ℕ × Job =>
      (op (p z.2.1 z.2.2.1) z.2.2.2).map (label z.2.1 z.2.2.1)) :=
    Primrec.option_map (g := fun z : ℕ × Job => label z.2.1 z.2.2.1)
      (ho.comp (hp.comp hj hn) hu) (Primrec.encode.comp
        ((hj.comp .fst).pair ((hn.comp .fst).pair .snd)))
  have hr : Primrec (readCode Job) := Primrec.decode₂
  exact Primrec.option_bind
    (g := fun (_ : ℕ) (z : Job) => (op (p z.1 z.2.1) z.2.2).map (label z.1 z.2.1))
    hr hm

def weight (j n : ℕ) (l : Table) (u : Data) :=
  label j n u + label j n ((forward l u).getD default)

def capacity (p : Printer) (j n : ℕ) :=
  let l := p j n
  l.length + ((candidates l).map (weight j n l)).sum

private theorem sum_pr : Primrec (fun l : List ℕ => l.sum) := by
  have h := Primrec.list_foldl (h := fun (_ : List ℕ) (x : ℕ × ℕ) => x.1+x.2)
    Primrec.id (.const (0 : ℕ)) (Primrec.nat_add.comp (Primrec.fst.comp .snd)
      (Primrec.snd.comp .snd))
  exact h.of_eq (fun l => by simp [List.sum_eq_foldl])

theorem capacity_pr (hp : Primrec₂ p) : Primrec₂ (capacity p) := by
  have hl : Primrec (fun x : ℕ × ℕ => p x.1 x.2) := hp
  have hw : Primrec₂ (fun t : ℕ × ℕ => weight t.1 t.2 (p t.1 t.2)) := by
    have hj : Primrec (fun a : (ℕ × ℕ) × Data => a.1.1) := Primrec.fst.comp .fst
    have hn : Primrec (fun a : (ℕ × ℕ) × Data => a.1.2) := Primrec.snd.comp .fst
    exact Primrec.nat_add.comp (Primrec.encode.comp (hj.pair (hn.pair .snd)))
      (Primrec.encode.comp (hj.pair (hn.pair (Primrec.option_getD.comp
        (forward_pr.comp (hl.comp .fst) .snd) (.const default)))))
  exact Primrec.nat_add.comp (Primrec.list_length.comp hl)
    (sum_pr.comp (Primrec.list_map (candidates_pr.comp hl) hw))

theorem capacity_bounds {N j n : ℕ} (M : PortWalk.Tape.Machine (Fin N))
    (he : p j n = matrix M) {u v : Data} (h : forward (p j n) u = some v) :
    label j n u ≤ capacity p j n ∧ label j n v ≤ capacity p j n := by
  have hm : u ∈ candidates (p j n) := by rw [he] at h ⊢; exact candidates_complete M h
  have hw := List.mem_map_of_mem (f := weight j n (p j n)) hm
  have hs := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hw
  change weight j n (p j n) u ≤ _ at hs
  conv_lhs at hs => rw [weight,h,Option.getD_some]
  dsimp only [capacity]
  omega

end Stability.Unary
