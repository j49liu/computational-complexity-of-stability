import Stability.AppendixA.CounterApply

/-! # Primitive recursive one-step update on a variable transition table -/
namespace Stability.Counter.Print.Ordered
open PortWalk.Tape

set_option maxHeartbeats 500000

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem filter_pr {l : A → List B} {p : A → B → Bool}
    (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun x => (l x).filter (p x)) := by
  have hf := Primrec.list_foldr (h := fun x v =>
    if p x v.1 then v.1 :: v.2 else v.2) hl (.const [])
    (Primrec.ite (Primrec.eq.comp (hp.comp .fst (Primrec.fst.comp .snd)) (.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd))
  apply hf.of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons b s ih => simp [List.filter_cons,ih]

theorem row_pr : Primrec₂ row := Primrec.list_getD _

theorem scanned_pr : Primrec scanned :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst)
    ((Primrec.dom_finite Bool.toNat).comp (Primrec.fin_app.comp .snd (.const 1)))

variable {l : A → Table} {w : A → Header} {i : A → ℕ}

theorem accept_pr (hl : Primrec l) (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun x => accept (l x) (w x) (i x)) := by
  have hr := row_pr.comp hl hi
  have ht := Primrec.snd.comp hr
  have hv := Primrec.snd.comp ht
  exact Primrec.and.comp (Primrec.and.comp (Primrec.fst.comp hr)
    (Primrec.beq.comp (Primrec.fst.comp ht) (Primrec.fst.comp hw)))
    (Primrec.beq.comp (Primrec.fst.comp hv)
      (Primrec.fin_app.comp (Primrec.snd.comp hw) (Primrec.snd.comp hv)))

theorem predList_pr : Primrec₂ predList :=
  filter_pr (p := fun x : Table × Header => accept x.1 x.2)
    (Primrec.list_range.comp (Primrec.list_length.comp .fst))
    (accept_pr (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd)

theorem direction_pr (hl : Primrec l) (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun x => direction (l x) (w x) (i x)) := by
  have hv := row_pr.comp hl (scanned_pr.comp hw)
  have ht := row_pr.comp hl (Primrec.nat_sub.comp hi (.const 1))
  have hd : Primrec (fun t : Transition => delta t.2.2.2) :=
    (Primrec.dom_finite delta).comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hn : Primrec (fun t : Transition => -delta t.2.2.2) :=
    (Primrec.dom_finite (fun k => -delta k)).comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact Primrec.ite (Primrec.eq.comp hi (.const 0))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hv) (.const true))
      (hn.comp hv) (.const 0)) (hd.comp ht)

theorem position_pr (hl : Primrec l) (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun x => position (l x) (w x) (i x)) :=
  Primrec.ite (Primrec.eq.comp hi (.const 0)) (.const 0)
    (Primrec.succ.comp (Primrec.list_idxOf.comp (Primrec.nat_sub.comp hi (.const 1))
      (predList_pr.comp hl hw)))

theorem replace_pr {k : A → Fin 3} {b : A → Bool}
    (hw : Primrec w) (hk : Primrec k) (hb : Primrec b) :
    Primrec (fun x => replace (w x) (k x) (b x)) := by
  have he : Primrec₂ (fun x => replace (w x) (k x) (b x)) :=
    Primrec.ite (Primrec.eq.comp .snd (hk.comp .fst)) (hb.comp .fst)
      (Primrec.fin_app.comp (Primrec.snd.comp (hw.comp .fst)) .snd)
  exact Primrec.fin_curry.mpr he

theorem rawRetreat_pr (hl : Primrec l) (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun x => rawRetreat (l x) (w x) (i x)) := by
  have hd := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (row_pr.comp hl hi)))
  have hb : Primrec letter :=
    (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1)).decide
  exact ((Primrec.nat_div.comp hi (.const 2)).pair (replace_pr hw hd (hb.comp hi))).pair
    (((Primrec.dom_finite (fun k => -delta k)).comp hd).pair (.const 0))

theorem rawAdvance_pr : Primrec₂ rawAdvance := by
  have hi : Primrec (fun x : Table × Header => scanned x.2) := scanned_pr.comp .snd
  have hr := Primrec.snd.comp (row_pr.comp (Primrec.fst (α := Table)) hi)
  have ht := Primrec.snd.comp hr
  exact ((Primrec.fst.comp hr).pair (replace_pr .snd (.const 1) (Primrec.fst.comp ht))).pair
    (((Primrec.dom_finite delta).comp (Primrec.snd.comp ht)).pair (Primrec.succ.comp hi))

theorem rawDepart_pr (hl : Primrec l) (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun x => rawDepart (l x) (w x) (i x)) := by
  have hs := predList_pr.comp hl hw
  have hn := Primrec.list_length.comp hs
  exact Primrec.ite (Primrec.nat_lt.comp hi hn)
    (Primrec.option_some.comp (rawRetreat_pr hl hw ((Primrec.list_getD 0).comp hs hi)))
    (Primrec.ite ((Primrec.eq.comp hi hn).and (Primrec.eq.comp
      (Primrec.fst.comp (row_pr.comp hl (scanned_pr.comp hw))) (.const true)))
      (Primrec.option_some.comp (rawAdvance_pr.comp hl hw)) (.const none))

theorem forward_pr : Primrec₂ forward := by
  have hw : Primrec (fun x : Table × Data => x.2.1) := Primrec.fst.comp .snd
  have hd : Primrec (fun x : Table × Data => x.2.2) := Primrec.snd.comp .snd
  have hi := Primrec.snd.comp hd
  exact Primrec.ite
    ((Primrec.nat_lt.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp hw))
      (Primrec.list_length.comp .fst)).and
      (Primrec.eq.comp (direction_pr .fst hw hi) (Primrec.fst.comp hd)))
    (rawDepart_pr .fst hw (position_pr .fst hw hi)) (.const none)

end Stability.Counter.Print.Ordered
