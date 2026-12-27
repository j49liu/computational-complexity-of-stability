import Stability.Section11.QEAtRoots
import Stability.Section11.SignSamples

/-! Reduce an existential real variable to signs at roots and
at the two ends of the line. The sampling polynomial ignores factors
that vanish identically after specialization. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial
namespace Line

abbrev Data := Line × Bool × Bool

def addInfo (a : Request) (t : Tip × Data) : Data :=
  (if t.1.2 = 0 then t.2.1 else times a.1 t.2.1,
    decide (t.1.2 = a.2) && t.2.2.1,decide (bottom t.1 = a.2) && t.2.2.2)

def prepare (l : Pattern) : Cases Data :=
  l.foldr (fun a c => post (addInfo a) (both (tip a.1) c)) (ret (one,true,true))

def productAt (ρ : Env) (l : Pattern) :=
  (l.map (fun a => if poly ρ a.1 = 0 then 1 else poly ρ a.1)).prod

def allAt (s : ℝ[X] → ℤ) (ρ : Env) (l : Pattern) := ∀ a ∈ l, s (poly ρ a.1) = a.2

def Prepared (ρ : Env) (l : Pattern) (d : Data) :=
  poly ρ d.1 = productAt ρ l ∧ (d.2.1 = true ↔ allAt topSign ρ l) ∧
    (d.2.2 = true ↔ allAt botSign ρ l)

theorem prepare_spec (ρ : Env) (l : Pattern) : Gives ρ (prepare l) (Prepared ρ l) := by
  induction l with
  | nil => exact .ret (by simp [Prepared,productAt,allAt])
  | cons a l ih =>
    unfold prepare
    rw [List.foldr_cons]
    apply ((tip_spec ρ a.1).both ih).post
    rintro ⟨t,d⟩ ⟨ht,h⟩
    change t = info _ at ht
    change Prepared ρ l d at h
    subst t
    have ha (s : ℝ[X] → ℤ) :
        allAt s ρ (a::l) ↔ s (poly ρ a.1) = a.2 ∧ allAt s ρ l := by simp [allAt]
    refine ⟨?_,?_,?_⟩
    · change poly ρ (if (info (poly ρ a.1)).2 = 0 then d.1 else times a.1 d.1) = _
      have he : productAt ρ (a::l) =
          (if poly ρ a.1 = 0 then 1 else poly ρ a.1) * productAt ρ l := rfl
      rw [he]
      simp only [top_zero]
      split <;> simp [h.1]
    · simp only [addInfo,Bool.and_eq_true,decide_eq_true_eq,h.2.1,ha]; rfl
    · simp only [addInfo,Bool.and_eq_true,decide_eq_true_eq,h.2.2,ha,bottom_info]

theorem product_eq (ρ : Env) (l : Pattern) :
    productAt ρ l = signProduct (fun i : Fin l.length => poly ρ (l.get i).1) := by
  have h := List.map_ofFn (f := l.get) (g := fun a : Request =>
    if poly ρ a.1 = 0 then 1 else poly ρ a.1)
  rw [List.ofFn_get] at h
  rw [productAt,h,List.prod_ofFn]
  rfl

theorem forall_get {α : Type} (l : List α) (P : α → Prop) :
    (∀ i : Fin l.length, P (l.get i)) ↔ ∀ a ∈ l, P a := by
  constructor
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact h i
  exact fun h i => h _ (List.get_mem _ _)

theorem criterion (ρ : Env) (l : Pattern) (p : Line) (hp : poly ρ p = productAt ρ l) :
    (∃ x, matchesAt ρ l x) ↔ Found ρ p l ∨ Found ρ (diff p) l ∨
      allAt topSign ρ l ∨ allAt botSign ρ l := by
  let f := fun i : Fin l.length => poly ρ (l.get i).1
  let s := fun i : Fin l.length => (l.get i).2
  have hx (x : ℝ) : (∀ i, sgn ((f i).eval x) = s i) ↔ matchesAt ρ l x :=
    forall_get l (fun a => sgn ((poly ρ a.1).eval x) = a.2)
  have ha (g : ℝ[X] → ℤ) : (∀ i, g (f i) = s i) ↔ allAt g ρ l :=
    forall_get l (fun a => g (poly ρ a.1) = a.2)
  have he : signProduct f = poly ρ p := (product_eq ρ l).symm.trans hp.symm
  simpa only [hx,ha,he,Found,poly_diff] using realizes_iff_samples f s

def test (l : Pattern) : Cases Bool :=
  bind (prepare l) fun d =>
    post (fun b => b.1 || b.2 || d.2.1 || d.2.2) (both (atRoots d.1 l) (atRoots (diff d.1) l))

theorem test_spec (ρ : Env) (l : Pattern) :
    Gives ρ (test l) (fun b => b = true ↔ ∃ x, matchesAt ρ l x) := by
  apply (prepare_spec ρ l).bind
  rintro d ⟨hp,ht,hb⟩
  apply ((atRoots_spec ρ d.1 l).both (atRoots_spec ρ (diff d.1) l)).post
  rintro b ⟨h₁,h₂⟩
  simp only [Bool.or_eq_true,h₁,h₂,ht,hb,criterion ρ l d.1 hp,or_assoc]

theorem addInfo_pr : Primrec₂ addInfo := by
  have ht := Primrec.snd (α := Request) (β := Tip × Data)
  have hz := Primrec.snd.comp (Primrec.fst.comp ht)
  have hd := Primrec.snd.comp ht
  have hp := Primrec.fst.comp hd
  have hb := Primrec.snd.comp hd
  have ha := Primrec.snd.comp (Primrec.fst (α := Request) (β := Tip × Data))
  exact ((Primrec.ite (Primrec.eq.comp hz (.const 0)) hp
    (times_pr.comp (Primrec.fst.comp .fst) hp)).pair
    ((Primrec.and.comp (Primrec.eq.comp hz ha).decide (Primrec.fst.comp hb)).pair
      (Primrec.and.comp (Primrec.eq.comp (bottom_pr.comp (Primrec.fst.comp ht)) ha).decide
        (Primrec.snd.comp hb)))).to₂

theorem prepare_pr : Primrec prepare :=
  Primrec.list_foldr (h := fun (_ : Pattern) (t : Request × Cases Data) =>
    post (addInfo t.1) (both (tip t.1.1) t.2)) .id (.const _)
    (post_pr (f := fun z : Pattern × Request × Cases Data => addInfo z.2.1)
      (addInfo_pr.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd).to₂
      (both_pr.comp (tip_pr.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
        (Primrec.snd.comp .snd))).to₂

theorem test_pr : Primrec test := by
  refine bind_pr (c := prepare) (f := fun l d =>
    post (fun b => b.1 || b.2 || d.2.1 || d.2.2)
      (both (atRoots d.1 l) (atRoots (diff d.1) l))) prepare_pr ?_
  have hd := Primrec.snd (α := Pattern) (β := Data)
  have hp := Primrec.fst.comp hd
  have hb := Primrec.snd.comp (hd.comp (Primrec.fst (β := Bool × Bool)))
  exact (post_pr (f := fun (z : Pattern × Data) (b : Bool × Bool) =>
    b.1 || b.2 || z.2.2.1 || z.2.2.2)
    (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.fst.comp .snd)
      (Primrec.snd.comp .snd)) (Primrec.fst.comp hb)) (Primrec.snd.comp hb)).to₂
    (both_pr.comp (atRoots_pr.comp hp .fst) (atRoots_pr.comp (diff_pr.comp hp) .fst))).to₂

end Line

end Stability.QE
