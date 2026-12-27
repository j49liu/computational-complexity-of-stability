import Stability.Section11.ExpList

/-! # Coefficients of the Gaussian multiple of a polynomial list

A source term with exponent a contributes to k precisely when k=a+2j.
In that case the multiplier is the product of (-1)^jᵢ/jᵢ! over the
physical coordinates, including the first two. -/
noncomputable section
namespace Stability.Gaussian
open Plane Pad Power Scalar Numeric Finset

variable {n d : ℕ}

def powers (a : Multi n) : Fin (n+2) → ℕ := vec a.1.1 a.1.2 a.2

def pack (u : Fin (n+2) → ℕ) : Multi n := ((u 0,u 1),fun i => u i.succ.succ)

theorem powers_pack (u : Fin (n+2) → ℕ) : powers (pack u) = u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  simp [powers,pack,vec]

theorem powers_pr (n : ℕ) : Primrec (powers (n := n)) :=
  vec_pr (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd

theorem pack_pr (n : ℕ) : Primrec (pack (n := n)) :=
  ((Primrec.fin_app.comp .id (.const 0)).pair (Primrec.fin_app.comp .id (.const 1))).pair
    (tuple_pr fun i => Primrec.fin_app.comp .id (.const i.succ.succ))

theorem degree_powers (a : Multi n) : degree a = ∑ i, powers a i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [powers,vec,degree,add_assoc]

theorem monomial_powers (x : Space n) (a : Multi n) :
    monomial x a = ∏ i, ((sep n).symm x i) ^ powers a i := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  change _ = vec (x.1 0) (x.1 1) x.2 0 ^ powers a 0 *
    (vec (x.1 0) (x.1 1) x.2 1 ^ powers a 1 *
      ∏ i : Fin n, vec (x.1 0) (x.1 1) x.2 i.succ.succ ^ powers a i.succ.succ)
  simp [powers,vec,monomial,mul_assoc]

def shift (a : Multi n) (j : Fin (n+2) → ℕ) : Multi n :=
  pack fun i => powers a i + 2 * j i

def recover (a k : Multi n) : Fin (n+2) → ℕ :=
  fun i => (powers k i - powers a i)/2

theorem shift_pr (n : ℕ) : Primrec₂ (shift (n := n)) := by
  change Primrec (fun p : Multi n × (Fin (n+2) → ℕ) => shift p.1 p.2)
  exact (pack_pr n).comp (tuple_pr fun i =>
    Primrec.nat_add.comp (Primrec.fin_app.comp ((powers_pr n).comp .fst) (.const i))
      (Primrec.nat_mul.comp (.const 2) (Primrec.fin_app.comp .snd (.const i))))

theorem recover_pr (n : ℕ) : Primrec₂ (recover (n := n)) := by
  change Primrec (fun p : Multi n × Multi n => recover p.1 p.2)
  exact tuple_pr fun i => Primrec.nat_div.comp
    (Primrec.nat_sub.comp (Primrec.fin_app.comp ((powers_pr n).comp .snd) (.const i))
      (Primrec.fin_app.comp ((powers_pr n).comp .fst) (.const i))) (.const 2)

theorem recover_shift (a : Multi n) (j : Fin (n+2) → ℕ) : recover a (shift a j) = j := by
  funext i
  simp [shift,recover,powers_pack]

theorem shift_inj (a : Multi n) : Function.Injective (shift a) :=
  Function.LeftInverse.injective (recover_shift a)

theorem degree_shift (a : Multi n) (j : Fin (n+2) → ℕ) :
    degree (shift a j) = degree a + ∑ i, 2*j i := by
  simp only [degree_powers,shift,powers_pack,sum_add_distrib]

theorem monomial_shift (x : Space n) (a : Multi n) (j : Fin (n+2) → ℕ) :
    monomial x (shift a j) = monomial x a * ∏ i, ((sep n).symm x i)^(2*j i) := by
  simp only [monomial_powers,shift,powers_pack,pow_add,prod_mul_distrib]

def scalar (i : ℕ) : QCode :=
  mulQ (if i%2 = 0 then natQ 1 else negQ (natQ 1)) (invQ (natQ i.factorial))

theorem scalar_pr : Primrec scalar :=
  mulQ_pr.comp (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2))
    (.const 0)) (.const _) (.const _))
    (invQ_pr.comp (natQ_pr.comp Plane.Taylor.factorial_pr))

theorem scalar_val (i : ℕ) : val (scalar i) = (-1:ℝ)^i / i.factorial := by
  by_cases h : i%2 = 0 <;> simp [scalar,neg_one_pow_eq_ite,Nat.even_iff,h,div_eq_mul_inv]

def product (l : List (Fin d)) (j : Fin d → ℕ) : QCode :=
  l.foldr (fun i q => mulQ (scalar (j i)) q) (natQ 1)

theorem product_pr (l : List (Fin d)) : Primrec (product l) := by
  induction l with
  | nil => exact Primrec.const _
  | cons i l ih => exact mulQ_pr.comp (scalar_pr.comp (Primrec.fin_app.comp .id (.const i))) ih

theorem product_val (l : List (Fin d)) (j : Fin d → ℕ) :
    val (product l j) = (l.map (fun i => (-1:ℝ)^(j i)/(j i).factorial)).prod := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    change val (mulQ _ (product l j)) = _
    rw [mul_val,scalar_val,ih]
    rfl

def multiplier (j : Fin d → ℕ) := product univ.toList j

theorem multiplier_val (j : Fin d → ℕ) :
    val (multiplier j) = ∏ i, (-1:ℝ)^(j i)/(j i).factorial := by
  rw [multiplier,product_val,← List.prod_toFinset _ (nodup_toList univ),toList_toFinset]


def term (p : Multi n × VectorCode n) (k : Multi n) :=
  let j := recover p.1 k
  if shift p.1 j = k then ExpList.times (multiplier j) p.2 else Poly.zeroVec n

theorem term_pr (n : ℕ) : Primrec₂ (term (n := n)) := by
  have ha := Primrec.fst (α := Multi n × VectorCode n) (β := Multi n)
  have hj := (recover_pr n).comp (Primrec.fst.comp ha) .snd
  exact (Primrec.ite (Primrec.eq.comp ((shift_pr n).comp (Primrec.fst.comp ha) hj) .snd)
    ((ExpList.times_pr n).comp ((product_pr univ.toList).comp hj)
      (Primrec.snd.comp ha)) (.const _)).to₂

theorem shifted (p : Multi n × VectorCode n) (j : Fin (n+2) → ℕ) :
    Power.read (term p (shift p.1 j)) = val (multiplier j) • Power.read p.2 := by
  simp [term,recover_shift,ExpList.read_times]

theorem other (p : Multi n × VectorCode n) {k : Multi n}
    (hk : k ∉ Set.range (shift p.1)) : Power.read (term p k) = 0 := by
  simp [term,show shift p.1 (recover p.1 k) ≠ k from fun h => hk ⟨_,h⟩]

def coeff (l : Poly.Table n) (k : Multi n) :=
  l.foldr (fun p v => Poly.plus (term p k) v) (Poly.zeroVec n)

theorem coeff_pr (n : ℕ) : Primrec₂ (coeff (n := n)) := by
  change Primrec (fun z : Poly.Table n × Multi n => coeff z.1 z.2)
  refine Primrec.list_foldr (h := fun (z : Poly.Table n × Multi n)
    (p : (Multi n × VectorCode n) × VectorCode n) => Poly.plus (term p.1 z.2) p.2)
    .fst (.const (Poly.zeroVec n)) ?_
  exact ((Poly.plus_pr n).comp ((term_pr n).comp (Primrec.fst.comp .snd)
    (Primrec.snd.comp .fst)) (Primrec.snd.comp .snd)).to₂

end Stability.Gaussian
