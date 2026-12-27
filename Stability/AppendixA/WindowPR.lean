import Stability.AppendixA.WindowCode

/-! Primitive recursive translations between the window and logical labels. -/
noncomputable section
namespace Stability.WindowCode
open Unary Counter.Print Counter.Print.Ordered PortWalk.Tape


theorem join_pr : Primrec₂ join :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 24) (Primrec.encode.comp .fst))
    ((Primrec.dom_finite (fun t => (number t).val)).comp .snd)

theorem body_pr : Primrec body :=
  (Primrec.ofNat Core).comp (Primrec.nat_div.comp .id (.const 24))

theorem mod_pr : Primrec (Fin.ofNat 24) := by
  have h := Primrec.nat_rec' (h := fun (_ : ℕ) (p : ℕ × Index) => p.2 + 1) Primrec.id
    (.const (0 : Index)) ((Primrec.dom_finite (fun t : Index => t+1)).comp
      (Primrec.snd.comp .snd)).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    simp only [ih,Fin.ofNat_eq_cast]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast]
    change (n%24+1)%24 = (n+1)%24
    omega

theorem part_pr : Primrec part := (Primrec.dom_finite number.symm).comp mod_pr

theorem orientation_pr : Primrec orientation :=
  Primrec.ite (Primrec.eq.comp .id (.const (-1))) (.const 0)
    (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 2))

theorem record_pr : Primrec₂ record :=
  ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))).pair
    (Primrec.snd.comp .snd)).pair (((Primrec.dom_finite delta).comp (Primrec.fst.comp .snd)).pair
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))))

theorem expand_pr : Primrec expand :=
  Primrec.encode.comp ((Primrec.fst.comp body_pr).pair
    ((Primrec.fst.comp (Primrec.snd.comp body_pr)).pair (record_pr.comp body_pr part_pr)))

theorem compress_pr : Primrec compress := by
  have hr : Primrec (fun y => (readCode Job y).getD default) :=
    Primrec.option_getD.comp .decode₂ (.const _)
  have hz := Primrec.snd.comp (Primrec.snd.comp hr)
  have hc : Primrec (fun z : Data => z.1.1) := Primrec.fst.comp .fst
  have ht : Primrec token :=
    (orientation_pr.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .fst)
  exact join_pr.comp ((Primrec.fst.comp hr).pair ((Primrec.fst.comp (Primrec.snd.comp hr)).pair
    ((hc.comp hz).pair (Primrec.snd.comp (Primrec.snd.comp hz))))) (ht.comp hz)


end Stability.WindowCode
