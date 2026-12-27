import Stability.AppendixA.CounterOrderedCompiler

/-! # The record operation after validation of the timing header

The two algorithms take the transcript of cutoff simulations, j, T,
and the packed record. Their definitions do not use an oracle for the
running time. Correctness is proved for transcripts of the printer.
-/
namespace Stability.Counter.Print.Padding
open PortWalk PortWalk.Tape Rates.Universal

abbrev Input := ℕ × ℕ × Transcript

variable {A : Type} [Primcodable A]

theorem sum_pr {f : A → ℕ → ℕ} (hf : Primrec₂ f) {n : A → ℕ} (hn : Primrec n) :
    Primrec (fun x => ∑ i ∈ Finset.range (n x), f x i) := by
  have h := Primrec.nat_rec' (h := fun x v => v.2 + f x v.1) hn (.const (0 : ℕ))
    (Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd)))
  apply h.of_eq
  intro x
  induction n x with
  | zero => simp
  | succ k ih => exact congrArg (· + f x k) ih |>.trans (Finset.sum_range_succ _ _).symm

theorem answer_pr : Primrec₂ answer := Primrec.list_getD none

theorem observed_pr {t : A → ℕ} {l : A → Transcript} {i : A → ℕ}
    (ht : Primrec t) (hl : Primrec l) (hi : Primrec i) :
    Primrec (fun x => observed (t x) (l x) (i x)) :=
  Primrec.fst.comp (Primrec.option_getD.comp (answer_pr.comp hl hi)
    ((Primrec.succ.comp ht).pair (.const [])))

private theorem observed_sum_aux {f : A → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ (fun x n => ∑ i ∈ Finset.range (n+1), f x i) :=
  sum_pr (f := fun x : A × ℕ => f x.1) (n := fun x => x.2 + 1)
    (hf.comp (Primrec.fst.comp .fst) .snd) (Primrec.nat_add.comp .snd (.const 1))

theorem observed_sum_pr :
    Primrec (fun x : Input × ℕ =>
      ∑ i ∈ Finset.range (x.2+1), observed x.1.2.1 x.1.2.2 i) := by
  have ht : Primrec (fun x : Input => x.2.1) := Primrec.fst.comp .snd
  have hl : Primrec (fun x : Input => x.2.2) := Primrec.snd.comp .snd
  exact observed_sum_aux (f := fun x : Input => observed x.2.1 x.2.2)
    (observed_pr (ht.comp .fst) (hl.comp .fst) .snd)

theorem test_pr : Primrec₂ (fun (x : Input) n =>
    decide (clock (fun _ => observed x.2.1 x.2.2) x.1 n = x.2.1)) := by
  have ht : Primrec (fun x : Input => x.2.1) := Primrec.fst.comp .snd
  exact (Primrec.eq.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.fst.comp .fst) .snd) (.const 11)) observed_sum_pr)
    (ht.comp .fst)).decide

theorem find_pr {n : A → ℕ} {p : A → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec (fun x => (List.range (n x)).find? (p x)) :=
  (Primrec.list_head?.comp
    (Ordered.filter_pr (Primrec.list_range.comp hn) hp)).of_eq
    (fun _ => List.head?_filter)

theorem selected_pr :
    Primrec (fun x : Input => select x.1 x.2.1 x.2.2) := by
  have ht : Primrec (fun x : Input => x.2.1) := Primrec.fst.comp .snd
  exact find_pr (Primrec.succ.comp ht) test_pr

def checked (x : Input) := recover x.1 x.2.1 x.2.2

theorem checked_pr : Primrec checked := by
  have hl : Primrec (fun x : Input => x.2.2) := Primrec.snd.comp .snd
  exact Primrec.option_bind
    (g := fun (x : Input) n => (answer x.2.2 n).map (fun v : ℕ × Table => (n,v.2))) selected_pr
    (Primrec.option_map (g := fun (z : Input × ℕ) (v : ℕ × Table) => (z.2,v.2))
      (answer_pr.comp (hl.comp .fst) .snd)
      ((Primrec.snd.comp .fst).pair (Primrec.snd.comp .snd)))

def execute (f : Table → Ordered.Data → Option Ordered.Data)
    (x : Input) (z : Ordered.Data) : Option Ordered.Data :=
  (checked x).bind (fun v => f v.2 z)

theorem execute_pr {f : Table → Ordered.Data → Option Ordered.Data} (hf : Primrec₂ f) :
    Primrec₂ (execute f) :=
  Primrec.option_bind
    (g := fun (x : Input × Ordered.Data) (v : ℕ × Table) => f v.2 x.2)
    (checked_pr.comp .fst) (hf.comp (Primrec.snd.comp .snd) (Primrec.snd.comp .fst))

def submit (p : Printer) (c : Cost) (j T : ℕ) : Input := (j,T,probes p c j T)

theorem execute_iff (f : Table → Ordered.Data → Option Ordered.Data) (p : Printer) (c : Cost)
    (j T : ℕ) (x y : Ordered.Data) :
    execute f (submit p c j T) x = some y ↔
      ∃ n, clock c j n = T ∧ f (p j n) x = some y := by
  rw [execute,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨n,r⟩,hr,he⟩
    obtain ⟨ht,rfl⟩ := (recover_iff p c j n T r).mp hr
    exact ⟨n,ht,he⟩
  rintro ⟨n,ht,he⟩
  exact ⟨(n,p j n),(recover_iff p c j n T _).mpr ⟨ht,rfl⟩,he⟩

theorem execute_at (f : Table → Ordered.Data → Option Ordered.Data) (p : Printer) (c : Cost)
    (j n : ℕ) (x : Ordered.Data) :
    execute f (submit p c j (clock c j n)) x = f (p j n) x := by
  have he : checked (submit p c j (clock c j n)) = some (n,p j n) :=
    (recover_iff p c j n _ _).mpr ⟨rfl,rfl⟩
  rw [execute,he]
  rfl

theorem checked_compiler :
    ∃ p : Printer, Primrec₂ p ∧
    Primrec₂ (execute Ordered.forward) ∧ Primrec₂ (execute Ordered.inverse) ∧
    (∀ c j T x y,
      execute Ordered.inverse (submit p c j T) y = some x ↔
      execute Ordered.forward (submit p c j T) x = some y) ∧
    ∀ j n, ∃ N : ℕ, 0 < N ∧ ∃ M : Machine (Fin N), p j n = matrix M ∧
      ((∃ u, Infinite (Ordered.ports M).step u) ↔ ¬U j n) ∧
      ((∃ u, TwoSided (Ordered.ports M).step u) ↔ ¬U j n) ∧
      ∀ c x d a z, execute Ordered.forward (submit p c j (clock c j n))
        (Ordered.headCode (view x),d,a) = some z ↔
          ∃ i y k, (Ordered.headCode (view x),d,a) = Ordered.code (Ordered.entry M (view x) i) ∧
            (Ordered.ports M).step (x,i) = some (y,k) ∧ z = Ordered.code (Ordered.output M y k) := by
  obtain ⟨p,hp,h⟩ := Ordered.ordered_compiler
  refine ⟨p,hp,execute_pr Ordered.forward_pr,execute_pr Ordered.inverse_pr,?_,?_⟩
  · intro c j T x y
    rw [execute_iff,execute_iff]
    apply exists_congr
    intro n
    obtain ⟨_,_,M,he,_⟩ := h j n
    rw [he,Ordered.inverse_iff]
  intro j n
  obtain ⟨N,hN,M,he,_,hi,ht⟩ := h j n
  refine ⟨_,hN,M,he,hi,ht,?_⟩
  intro c x d a z
  rw [execute_at,he]
  exact Ordered.forward_iff _ _ _ _ _

end Stability.Counter.Print.Padding
