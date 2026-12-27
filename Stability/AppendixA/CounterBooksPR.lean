import Stability.AppendixA.CounterBooks

/-! # Primitive recursiveness of the binary instruction printer -/

namespace Stability.Counter.Print
open Encodable

set_option maxHeartbeats 600000

variable {A : Type} [Primcodable A]

theorem jumpBook_pr : Primrec jumpBook :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1)).pair (.const [])

theorem page_pr : Primrec₂ page := by
  have h : Primrec (fun x : ℕ × Book => jumpLabel x.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst) (.const 1)
  have hv : Primrec (fun x : ℕ × Book => x.2.1) := Primrec.fst.comp .snd
  have hr : Primrec (fun x : ℕ × Book =>
      ((jumpLabel x.1,true,1,false,true,x.2.1,x.2.1) : Row)) :=
    h.pair ((Primrec.const true).pair ((Primrec.const (1 : Fin 3)).pair
      ((Primrec.const false).pair ((Primrec.const true).pair (hv.pair hv)))))
  exact Primrec.list_cons.comp hr (Primrec.snd.comp .snd)

theorem bitBook_pr {d : A → Fin 3} {x y : A → Bool} {l h : A → Book}
    (hd : Primrec d) (hx : Primrec x) (hy : Primrec y) (hl : Primrec l) (hh : Primrec h) :
    Primrec (fun a => bitBook (d a) (x a) (y a) (l a) (h a)) := by
  have hn : Primrec (fun a => bitLabel (d a) (x a) (y a) (l a).1 (h a).1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.encode.comp
      (hd.pair (hx.pair (hy.pair ((Primrec.fst.comp hl).pair (Primrec.fst.comp hh))))))) (.const 2)
  have hr : Primrec (fun a =>
      ((bitLabel (d a) (x a) (y a) (l a).1 (h a).1,
        true,d a,x a,y a,(l a).1,(h a).1) : Row)) :=
    hn.pair ((Primrec.const true).pair
      (hd.pair (hx.pair (hy.pair ((Primrec.fst.comp hl).pair (Primrec.fst.comp hh))))))
  exact hn.pair (Primrec.list_cons.comp hr
    (Primrec.list_append.comp (Primrec.snd.comp hl) (Primrec.snd.comp hh)))

theorem skipBook_pr (d : Fin 3) : Primrec₂ (skipBook d) :=
  Primrec.nat_rec' (h := fun (_ : ℕ × Book) v => bitBook d false true v.2 v.2)
    .fst .snd (bitBook_pr (.const d) (.const false) (.const true)
      (Primrec.snd.comp .snd) (Primrec.snd.comp .snd))

theorem putBook_pr : Primrec₂ putBook :=
  Primrec.list_foldr (h := fun (_ : Bits × Book) v => bitBook 2 v.1 v.1 v.2 v.2)
    .fst .snd (bitBook_pr (.const 2) (Primrec.fst.comp .snd) (Primrec.fst.comp .snd)
      (Primrec.snd.comp .snd) (Primrec.snd.comp .snd))

theorem chooseBit_pr {a : A → Bool} {hit miss : A → Book}
    (ha : Primrec a) (hh : Primrec hit) (hm : Primrec miss) :
    Primrec (fun x => chooseBit (a x) (hit x) (miss x)) :=
  bitBook_pr (.const 2) (.const false) (.const true)
    (Primrec.ite (Primrec.eq.comp ha (.const true)) hm hh)
    (Primrec.ite (Primrec.eq.comp ha (.const true)) hh hm)

theorem testBook_pr {n : A → ℕ} {w : A → Bits} {yes no : A → Book}
    (hn : Primrec n) (hw : Primrec w) (hy : Primrec yes) (hz : Primrec no) :
    Primrec (fun a => testBook (n a) (w a) (yes a) (no a)) := by
  refine Primrec.list_rec
    (h := fun a v => chooseBit v.1 v.2.2 (skipBook 0 (n a - v.2.1.length) (no a)))
    hw ((skipBook_pr 0).comp hn hy) ?_
  apply chooseBit_pr (Primrec.fst.comp .snd) (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact (skipBook_pr 0).comp (Primrec.nat_sub.comp (hn.comp .fst)
    (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))) (hz.comp .fst)

theorem windowBook_pr {a b c d : A → Bits} {yes no : A → Book}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d)
    (hy : Primrec yes) (hz : Primrec no) :
    Primrec (fun x => windowBook (a x) (b x) (c x) (d x) (yes x) (no x)) := by
  have hw := Primrec.list_append.comp (Primrec.list_reverse.comp ha) hb
  have hu := Primrec.list_append.comp (Primrec.list_reverse.comp hc) hd
  exact (skipBook_pr 0).comp (Primrec.list_length.comp ha)
    (testBook_pr (Primrec.list_length.comp hw) hw
      (putBook_pr.comp hu ((skipBook_pr 0).comp (Primrec.list_length.comp hd) hy))
      ((skipBook_pr 2).comp (Primrec.list_length.comp ha) hz))

theorem xor_pr : Primrec₂ xor := by
  exact (Primrec.cond (Primrec.fst (α := Bool) (β := Bool))
    (Primrec.cond .snd (.const false) (.const true)) .snd).of_eq fun ⟨a,b⟩ => by
      cases a <;> cases b <;> rfl

theorem attemptBook_pr {q : A → Oriented} {r : A → Rule} {miss : A → Book}
    (hq : Primrec q) (hr : Primrec r) (hm : Primrec miss) :
    Primrec (fun x => attemptBook (q x) (r x) (miss x)) := by
  have h₁ := Primrec.snd.comp hr
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  have h₄ := Primrec.snd.comp h₃
  have h₅ := Primrec.snd.comp h₄
  have ha := Primrec.fst.comp h₂
  have hb := Primrec.fst.comp h₃
  have hc := Primrec.fst.comp h₄
  have hd := Primrec.fst.comp h₅
  have he := Primrec.snd.comp h₅
  have hs := Primrec.snd.comp hq
  have ht := jumpBook_pr.comp (Primrec.encode.comp ((Primrec.fst.comp h₁).pair
    (xor_pr.comp hs he)))
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hq) (Primrec.fst.comp hr))
    (Primrec.ite (Primrec.eq.comp hs (.const true))
      (windowBook_pr hb ha hd hc ht hm) (windowBook_pr ha hb hc hd ht hm)) hm

theorem scanBook_pr : Primrec₂ scanBook :=
  Primrec.list_foldr (h := fun x : Oriented × List Rule =>
    fun v => attemptBook x.1 v.1 v.2)
    .snd (.const haltBook) (attemptBook_pr (Primrec.fst.comp .fst)
      (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

theorem both_pr : Primrec both :=
  Primrec.list_cons.comp (Primrec.id.pair (.const false))
    (Primrec.list_cons.comp (Primrec.id.pair (.const true)) (.const []))

theorem pages_pr : Primrec₂ pages := by
  have h : Primrec (fun x : List Control × List Rule => x.1.flatMap both) :=
    Primrec.list_flatMap (g := fun _ => both) .fst (both_pr.comp .snd)
  exact Primrec.list_flatMap
    (g := fun x q => page (encode q) (scanBook q x.2)) h
    (page_pr.comp (Primrec.encode.comp .snd) (scanBook_pr.comp .snd (Primrec.snd.comp .fst)))

end Stability.Counter.Print
