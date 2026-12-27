import Stability.Section10.FactorListsMap

/-! # Independent products of rational polynomial fields

The coding is primitive recursive in both inputs. Each factor
occupies its own block of output coordinates, so top coefficients
from the different blocks cannot cancel one another. -/
noncomputable section
namespace Stability.Factor
open Plane Pad Power Euler Scalar Numeric Rates

variable {n m d j i : ℕ}

theorem append_pr {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → Fin n → β} {g : α → Fin m → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => Fin.append (f x) (g x)) := by
  apply tuple_pr
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa only [Fin.append_left,id_eq] using Primrec.fin_app.comp hf (.const a)
  · simpa only [Fin.append_right,id_eq] using Primrec.fin_app.comp hg (.const b)

theorem leftExp_pr (n m : ℕ) : Primrec (leftExp (n := n) m) :=
  Primrec.fst.pair (append_pr .snd (.const _))

theorem leftVec_pr (n m : ℕ) : Primrec (leftVec (n := n) m) :=
  Primrec.fst.pair (append_pr .snd (.const _))

theorem rightExp_pr (n m : ℕ) : Primrec (rightExp (m := m) n) := by
  refine (Primrec.const _).pair (append_pr (.const _) (append_pr .snd (tuple_pr ?_)))
  intro i
  fin_cases i
  · exact Primrec.fst.comp .fst
  · exact Primrec.snd.comp .fst

theorem rightVec_pr (n m : ℕ) : Primrec (rightVec (m := m) n) := by
  refine (Primrec.const _).pair (append_pr (.const _) (append_pr .snd (tuple_pr ?_)))
  intro i
  fin_cases i
  · exact Primrec.fst.comp (Net.unpack_pr.comp .fst)
  · exact Primrec.snd.comp (Net.unpack_pr.comp .fst)

def productTable (s : Poly.Table n) (t : Poly.Table m) : Poly.Table (n+(m+2)) :=
  s.map (liftTerm (leftExp m) (leftVec m)) ++ t.map (liftTerm (rightExp n) (rightVec n))

def index (n m j i : ℕ) := Poly.encode (productTable (Poly.decode n i) (Poly.decode m j))

theorem index_pr₂ (n m : ℕ) : Primrec₂ (index n m) :=
  ((Poly.encode_pr _).comp (Primrec.list_append.comp
    ((lift_pr (leftExp_pr n m) (leftVec_pr n m)).comp ((Poly.decode_pr n).comp .snd))
    ((lift_pr (rightExp_pr n m) (rightVec_pr n m)).comp ((Poly.decode_pr m).comp .fst)))).to₂

theorem index_pr (n m j : ℕ) : Primrec (index n m j) :=
  (index_pr₂ n m).comp (.const j) .id

theorem split_product (s : Poly.Table n) (t : Poly.Table m) (x : Space (n+(m+2))) :
    split n m (Poly.eval (productTable s t) x) =
      (Poly.eval s (split n m x).1,Poly.eval t (split n m x).2) := by
  rw [productTable,append_eval,map_add,
    lift_eval (split n m) (LinearMap.inl ℝ _ _) (split_left m) (left_monomial x),
    lift_eval (split n m) (LinearMap.inr ℝ _ _) (split_right n) (right_monomial x)]
  simp

theorem conjugate (n m j i : ℕ) (x : Space (n+(m+2))) :
    split n m (Poly.field (n+(m+2)) (index n m j i) x) =
      (Poly.field n i (split n m x).1,Poly.field m j (split n m x).2) := by
  rw [Poly.field,index,Poly.decode_encode,split_product]
  rfl

theorem right_first (t : Poly.Table m) (k : Multi (n+(m+2))) :
    (split n m (Power.read (Poly.coeff
      (t.map (liftTerm (rightExp n) (rightVec n))) k))).1 = 0 := by
  by_cases h : ∃ j : Multi m, rightExp n j = k
  · obtain ⟨j,rfl⟩ := h
    rw [lift_coeff (split n m) (LinearMap.inr ℝ _ _) (split_right n) (right_inj n m)]
    rfl
  · rw [outside t (not_exists.mp h),map_zero]
    rfl

theorem exact_degree {s : Poly.Table n} {t : Poly.Table m}
    (hs : Poly.ExactDegree d s) (ht : Poly.ExactDegree d t) :
    Poly.ExactDegree d (productTable s t) := by
  constructor
  · intro k hk
    rw [productTable,append_coeff,
      upper_degree (split n m) (LinearMap.inl ℝ _ _) (split_left m)
        (left_inj n m) (left_degree m) hs k hk,
      upper_degree (split n m) (LinearMap.inr ℝ _ _) (split_right n)
        (right_inj n m) (right_degree n) ht k hk,add_zero]
  obtain ⟨j,hj,hv⟩ := hs.2
  refine ⟨leftExp m j,by simpa using hj,fun hz => hv ?_⟩
  have he := congrArg (fun z => (split n m z).1) hz
  simp only [productTable,append_coeff,map_add,Prod.fst_add,
    lift_coeff (split n m) (LinearMap.inl ℝ _ _) (split_left m) (left_inj n m),
    right_first,add_zero,map_zero] at he
  exact he

theorem domain (hi : Poly.Domain n d i) (hj : Poly.Domain m d j) :
    Poly.Domain (n+(m+2)) d (index n m j i) := by
  constructor
  · apply (split n m).injective
    rw [conjugate,map_zero]
    exact Prod.ext hi.1 hj.1
  · rw [index,Poly.decode_encode]
    exact exact_degree hi.2 hj.2

end Stability.Factor

