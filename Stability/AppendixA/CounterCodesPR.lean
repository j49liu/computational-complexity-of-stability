import Stability.AppendixA.CounterCodes

/-! # Primitive recursiveness of the exchange-rule printer -/
namespace Stability.Counter.Print

theorem zeros_pr : Primrec zeros := by
  have h : Primrec (fun n : ℕ => (List.range n).map (fun _ => false)) :=
    Primrec.list_map (g := fun _ _ => false) .list_range (.const false)
  exact h.of_eq fun n => by simp [zeros]

theorem width_pr : Primrec width :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .id) (.const 6)

theorem entry_pr : Primrec₂ entry :=
  (Primrec.const 0).pair (Primrec.ite (Primrec.nat_lt.comp .snd .fst) .snd .fst)

theorem rawDen_pr : Primrec₂ rawDen :=
  Primrec.succ.comp (Primrec.nat_mod.comp (Primrec.snd.comp (Primrec.list_getD (0,0))) (.const 4))

theorem dest_pr : Primrec₂ dest :=
  entry_pr.comp (Primrec.list_length.comp .fst) (Primrec.fst.comp (Primrec.list_getD (0,0)))

theorem normal_pr : Primrec₂ normal := by
  have h1 : Primrec (fun x : Source × ℕ => 4*x.2) := Primrec.nat_mul.comp (.const 4) .snd
  have h2 := Primrec.nat_add.comp h1 (.const 2)
  have h3 := Primrec.nat_add.comp h1 (.const 3)
  have h4 : Primrec (fun x : Source × ℕ => 4*x.1.length) :=
    Primrec.nat_mul.comp (.const 4) (Primrec.list_length.comp .fst)
  have hd : Primrec (fun x : Source × ℕ => dest x.1 x.2) := dest_pr
  have hz := zeros_pr.comp rawDen_pr
  have hw := zeros_pr.comp (Primrec.nat_sub.comp rawDen_pr (.const 1))
  unfold Primrec₂ normal
  exact (Primrec.list_cons.comp (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (Primrec.pair (.const _) h1) (.const _)))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair hd (.const _)))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (Primrec.pair (.const _) h2) (Primrec.pair (.const _) (Primrec.pair hz (Primrec.pair hw (.const _))))))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (Primrec.pair (.const _) h3) (.const _)))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (Primrec.pair (.const _) h4) (.const _)))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (Primrec.pair (.const _) .snd) (.const _)))
      (.const _)))))))

theorem mark_pr : Primrec₂ mark := by
  have hz : Primrec (fun x : ℕ × TagData => zeros x.2.1) :=
    zeros_pr.comp (Primrec.fst.comp .snd)
  have ht : Primrec (fun x : ℕ × TagData => zeros (width x.1 - (x.2.1 + 2))) :=
    zeros_pr.comp (Primrec.nat_sub.comp (width_pr.comp .fst)
      (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)))
  exact Primrec.list_cons.comp (.const true)
    (Primrec.list_append.comp hz (Primrec.list_cons.comp (.const true) ht))

theorem small_pr : Primrec₂ small := by
  have hs : Primrec (fun x : TagData × ℕ => x.1.1) := Primrec.fst.comp .fst
  have hc : Primrec (fun x : TagData × ℕ =>
      if x.2 % x.1.2.1 = 0 then x.1.2.2.1 else x.1.2.2.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd
      (Primrec.fst.comp (Primrec.snd.comp .fst))) (.const 0))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))
  have hz : Primrec (fun x : TagData × ℕ => zeros x.2) := zeros_pr.comp .snd
  have ha := Primrec.list_append.comp hz (.const [true])
  unfold Primrec₂ small
  exact (Primrec.pair (Primrec.pair (.const _) hs) (Primrec.pair hc (Primrec.pair (.const _) (Primrec.pair ha (Primrec.pair hz (.const _))))))

private theorem head1_pr : Primrec (fun x : ℕ × TagData =>
      (((7,x.2.1),(5,0),[],zeros (width x.1),mark x.1 x.2,[],true) : Rule)) := by
  have hm : Primrec (fun x : ℕ × TagData => mark x.1 x.2) := mark_pr
  have hs : Primrec (fun x : ℕ × TagData => x.2.1) := Primrec.fst.comp .snd
  have hw : Primrec (fun x : ℕ × TagData => width x.1) := width_pr.comp .fst
  have hz := zeros_pr.comp hw
  exact ((Primrec.const 7).pair hs).pair ((Primrec.const (5,0)).pair
    ((Primrec.const []).pair (hz.pair (hm.pair (.const ([],true))))))

private theorem head2_pr : Primrec (fun x : ℕ × TagData =>
      (((6,0),(7,x.2.1),mark x.1 x.2,[],zeros x.2.2.1,zeros (width x.1-x.2.2.1),false) : Rule)) := by
  have hm : Primrec (fun x : ℕ × TagData => mark x.1 x.2) := mark_pr
  have hs : Primrec (fun x : ℕ × TagData => x.2.1) := Primrec.fst.comp .snd
  have ht : Primrec (fun x : ℕ × TagData => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hw : Primrec (fun x : ℕ × TagData => width x.1) := width_pr.comp .fst
  have hz' := zeros_pr.comp ht
  have hz'' := zeros_pr.comp (Primrec.nat_sub.comp hw ht)
  exact (Primrec.const (6,0)).pair (((Primrec.const 7).pair hs).pair
    (hm.pair ((Primrec.const []).pair (hz'.pair (hz''.pair (.const false))))))

private theorem ignore_pr {α β γ δ : Type}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {f : α → β → γ} (hf : Primrec₂ f) :
    Primrec₂ (fun x : δ × α => f x.2) :=
  hf.comp (Primrec.snd.comp .fst) .snd

private theorem series_pr : Primrec (fun x : ℕ × TagData => List.range (width x.1)) :=
  Primrec.list_range.comp (width_pr.comp .fst)

private theorem tail_pr :
    Primrec (fun x : ℕ × TagData => (List.range (width x.1)).map (small x.2)) :=
  Primrec.list_map series_pr (ignore_pr small_pr)

theorem scanRules_pr : Primrec₂ scanRules := by
  unfold Primrec₂ scanRules
  exact Primrec.list_cons.comp head1_pr (Primrec.list_cons.comp head2_pr tail_pr)

theorem special_pr : Primrec special := by
  have hi := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .id) (.const 1)
  have he := entry_pr.comp .id (.const 0)
  unfold special
  exact (Primrec.list_cons.comp (Primrec.pair (.const _) (Primrec.pair (Primrec.pair (.const _) hi) (.const _)))
      (Primrec.list_cons.comp (.const _)
      (Primrec.list_cons.comp (.const _)
      (Primrec.list_cons.comp (Primrec.pair (.const _) (Primrec.pair he (.const _)))
      (.const _)))))

theorem scans_pr : Primrec₂ scans := by
  have h : Primrec (fun x : Source × ℕ => 4*x.2) := Primrec.nat_mul.comp (.const 4) .snd
  have h1 := Primrec.nat_add.comp h (.const 1)
  have h2 := Primrec.nat_add.comp h (.const 2)
  have h3 := Primrec.nat_add.comp h (.const 3)
  have hd : Primrec (fun x : Source × ℕ => rawDen x.1 x.2) := rawDen_pr
  have he : Primrec (fun x : Source × ℕ => entry x.1.length (x.2+1)) :=
    entry_pr.comp (Primrec.list_length.comp .fst) (Primrec.succ.comp .snd)
  unfold Primrec₂ scans same
  exact (Primrec.list_cons.comp (Primrec.pair h (Primrec.pair hd (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (.const _) h1))))
      (Primrec.list_cons.comp (Primrec.pair h1 (Primrec.pair (.const _) (Primrec.pair he he)))
      (Primrec.list_cons.comp (Primrec.pair h2 (Primrec.pair (.const _) (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (.const _) .snd))))
      (Primrec.list_cons.comp (Primrec.pair h3 (Primrec.pair (.const _) (Primrec.pair (Primrec.pair (.const _) .snd) (Primrec.pair (.const _) .snd))))
      (.const _)))))

theorem tagList_pr : Primrec tagList := by
  have h : Primrec (fun x : Source => 4*x.length) := Primrec.nat_mul.comp (.const 4) .list_length
  have h1 := Primrec.nat_add.comp h (.const 1)
  unfold tagList same
  exact Primrec.list_append.comp (Primrec.list_cons.comp (Primrec.pair h (.const _))
      (Primrec.list_cons.comp (Primrec.pair h1 (.const _))
      (.const _)))
    (Primrec.list_flatMap (g := scans) (Primrec.list_range.comp .list_length) scans_pr)

theorem rules_pr : Primrec rules :=
  Primrec.list_append.comp (Primrec.list_append.comp (special_pr.comp .list_length)
    (Primrec.list_flatMap (g := normal) (Primrec.list_range.comp .list_length) normal_pr))
    (Primrec.list_flatMap (g := fun x => scanRules x.length) tagList_pr
      (scanRules_pr.comp (Primrec.list_length.comp .fst) .snd))

theorem controls_pr : Primrec allControls := by
  have hl : Primrec (fun x : Source => x.length) := Primrec.list_length
  unfold allControls
  refine Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_cons.comp (Primrec.pair (.const _) hl)
      (.const _))
    (Primrec.list_flatMap (g := fun _ i => [(0,i),(1,i),(2,i),(3,i)])
      (Primrec.list_range.comp hl) ?_))
    (Primrec.list_map (g := fun _ t => (7,t.1)) tagList_pr
      ((Primrec.const 7).pair (Primrec.fst.comp .snd)))
  unfold Primrec₂
  exact (Primrec.list_cons.comp (Primrec.pair (.const _) .snd)
      (Primrec.list_cons.comp (Primrec.pair (.const _) .snd)
      (Primrec.list_cons.comp (Primrec.pair (.const _) .snd)
      (Primrec.list_cons.comp (Primrec.pair (.const _) .snd)
      (.const _)))))

end Stability.Counter.Print
