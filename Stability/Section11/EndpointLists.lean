import Stability.Section11.EndpointLie
import Plane.Search

/-! Sparse rational arithmetic for the finite Lie derivative tests.
Multiple terms of the same degree are added at evaluation. -/
noncomputable section
namespace Stability.Endpoint.Code
open Plane Pad Power Euler Scalar Numeric

abbrev Term (m : ℕ) := (Fin m → ℕ) × QCode
abbrev Row (m : ℕ) := List (Term m)
abbrev Field (m : ℕ) := Fin m → Row m

variable {m n : ℕ}

def rat (a : QCode) := ((a.1:ℚ)-a.2.1)/(a.2.2+1)

@[simp] theorem rat_cast (a : QCode) : (rat a : ℝ) = val a := by
  simp [rat,val]

theorem rat_onto (q : ℚ) : ∃ a, rat a = q := by
  refine ⟨(q.num.toNat,(-q.num).toNat,q.den-1),?_⟩
  have hnum : (q.num.toNat:ℚ) - (-q.num).toNat = q.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  simp only [rat,hnum,Nat.cast_sub q.den_pos,Nat.cast_one,sub_add_cancel,Rat.num_div_den]

def term (a : Term m) : P m :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (rat a.2)

def poly (l : Row m) : P m := (l.map term).sum

@[simp] theorem nil : poly ([] : Row m) = 0 := by simp [poly]
@[simp] theorem cons (a : Term m) (l : Row m) : poly (a::l) = term a + poly l := by
  simp [poly]
@[simp] theorem append (l r : Row m) : poly (l++r) = poly l + poly r := by
  simp [poly]

theorem onto (p : P m) : ∃ l, poly l = p := by
  choose q hq using rat_onto
  let a (d : Fin m →₀ ℕ) : Term m := (Finsupp.equivFunOnFinite d,q (p.coeff d))
  refine ⟨p.support.toList.map a,?_⟩
  have ha (d : Fin m →₀ ℕ) : term (a d) = MvPolynomial.monomial d (p.coeff d) := by
    simp [term,a,hq]
  unfold poly
  rw [List.map_map,← List.sum_toFinset _ p.support.nodup_toList]
  simpa only [Finset.toList_toFinset,Function.comp_def,ha] using
    (show (∑ d ∈ p.support, term (a d)) = p from by simp only [ha]; exact p.as_sum.symm)

def system (B : Field m) : System m := fun i => poly (B i)

def ofTable (l : Poly.Table n) : Field (n+2) :=
  fun i => l.map fun p => (multiVec p.1, column p.2 i)

theorem ofTable_pr (n : ℕ) : Primrec (ofTable (n := n)) := by
  apply tuple_pr
  intro i
  exact Primrec.list_map (g := fun _ (a : Multi n × VectorCode n) => (multiVec a.1,column a.2 i)) .id
    (((multiVec_pr n).comp (Primrec.fst.comp .snd)).pair
      (Primrec.fin_app.comp ((column_pr n).comp (Primrec.snd.comp .snd)) (.const i))).to₂

theorem realization (l : Poly.Table n) :
    Realizes (Poly.eval l) (sep n).symm (system (ofTable l)) := by
  intro x i
  induction l with
  | nil => simp [Poly.eval,system,ofTable]
  | cons a l ih =>
    change _ = MvPolynomial.aeval _ (poly _)
    simp only [ofTable,List.map_cons,cons,map_add]
    change (sep n).symm (monomial x a.1 • Power.read a.2 + Poly.eval l x) i = _
    rw [map_add,Pi.add_apply,ih,map_smul,Pi.smul_apply,smul_eq_mul,column_eq,mono_vec]
    congr 1
    rw [term,MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [mul_comm]

def productTerm (a b : Term m) : Term m :=
  (fun i => a.1 i + b.1 i,mulQ a.2 b.2)

def times (l r : Row m) := l.flatMap fun a => r.map (productTerm a)

theorem times_pr (m : ℕ) : Primrec₂ (times (m := m)) := by
  have hp : Primrec₂ (productTerm (m := m)) :=
    ((tuple_pr fun i => Primrec.nat_add.comp
      (Primrec.fin_app.comp (Primrec.fst.comp .fst) (.const i))
      (Primrec.fin_app.comp (Primrec.fst.comp .snd) (.const i))).pair
      (mulQ_pr.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).to₂
  exact Primrec.list_flatMap (g := fun (z : Row m × Row m) a => z.2.map (productTerm a)) .fst
    (Primrec.list_map (g := fun z => productTerm z.2) (Primrec.snd.comp .fst)
      (hp.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

@[simp] theorem rat_mul (a b : QCode) : rat (mulQ a b) = rat a * rat b := by
  apply Rat.cast_injective (α := ℝ)
  simp

@[simp] theorem productTerm_spec (a b : Term m) :
    term (productTerm a b) = term a * term b := by
  simp only [productTerm,term,rat_mul,MvPolynomial.monomial_mul_monomial]
  congr 2
  ext j
  simp

@[simp] theorem times_spec (l r : Row m) : poly (times l r) = poly l * poly r := by
  have h (a : Term m) : poly (r.map (productTerm a)) = term a * poly r := by
    induction r with
    | nil => simp
    | cons b r ih => simp only [List.map_cons,cons,productTerm_spec,ih,mul_add]
  induction l with
  | nil => simp [times]
  | cons a l ih =>
    change poly (r.map (productTerm a) ++ times l r) = _
    rw [append,ih,h,cons,add_mul]

def diffTerm (i : Fin m) (a : Term m) : Term m :=
  (fun j => a.1 j - (if i = j then 1 else 0),mulQ a.2 (natQ (a.1 i)))

theorem diffTerm_pr (m : ℕ) : Primrec₂ (diffTerm (m := m)) := by
  refine Primrec.to₂ (Primrec.pair (tuple_pr fun j =>
    Primrec.nat_sub.comp (Primrec.fin_app.comp (Primrec.fst.comp .snd) (.const j))
      (Primrec.ite (Primrec.eq.comp .fst (.const j)) (.const 1) (.const 0)))
    (mulQ_pr.comp (Primrec.snd.comp .snd) (natQ_pr.comp
      (Primrec.fin_app.comp (Primrec.fst.comp .snd) .fst))))

theorem diffTerm_spec (i : Fin m) (a : Term m) :
    term (diffTerm i a) = MvPolynomial.pderiv i (term a) := by
  simp only [term,diffTerm,MvPolynomial.pderiv_monomial,rat_mul]
  have h (n : ℕ) : rat (natQ n) = n := by simp [rat,natQ]
  rw [h]
  congr 2
  ext j
  simp [Finsupp.tsub_apply,Finsupp.single_apply]

theorem diff_spec (i : Fin m) (l : Row m) :
    poly (l.map (diffTerm i)) = MvPolynomial.pderiv i (poly l) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [diffTerm_spec,ih]

def step (B : Field m) (l : Row m) : Row m :=
  (Finset.univ : Finset (Fin m)).toList.flatMap fun i => times (l.map (diffTerm i)) (B i)

theorem step_pr (m : ℕ) : Primrec₂ (step (m := m)) :=
  Primrec.list_flatMap
    (g := fun (z : Field m × Row m) i => times (z.2.map (diffTerm i)) (z.1 i))
    (.const Finset.univ.toList)
    (((times_pr m).comp (Primrec.list_map (g := fun a => diffTerm a.2) (Primrec.snd.comp .fst)
      ((diffTerm_pr m).comp (Primrec.snd.comp .fst) .snd).to₂)
      (Primrec.fin_app.comp (Primrec.fst.comp .fst) .snd)).to₂)

theorem flat_spec {α : Type} (l : List α) (f : α → Row m) :
    poly (l.flatMap f) = (l.map (fun i => poly (f i))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp] theorem step_spec (B : Field m) (l : Row m) :
    poly (step B l) = lie (system B) (poly l) := by
  rw [step,flat_spec,← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp [lie,system,diff_spec]

def energyCode (m : ℕ) := (onto (energy m)).choose

def iterate (B : Field m) (j : ℕ) := (step B)^[j] (energyCode m)

theorem iterate_pr (m : ℕ) : Primrec₂ (iterate (m := m)) :=
  Primrec.nat_iterate (h := fun a : Field m × ℕ => step a.1) .snd (.const (energyCode m))
    (((step_pr m).comp (Primrec.fst.comp .fst) .snd).to₂)

@[simp] theorem iterate_spec (B : Field m) (j : ℕ) :
    poly (iterate B j) = jet (system B) j := by
  induction j with
  | zero => exact (onto (energy m)).choose_spec
  | succ j ih =>
    rw [iterate,Function.iterate_succ_apply',step_spec,jet,← ih]
    rfl

end Stability.Endpoint.Code
