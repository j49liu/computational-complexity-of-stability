import Stability.Section02.Polynomial
import Plane.Taylor

/-! ## Exact coefficients for a nonpolynomial change of speed

For the classification without the global Lipschitz promise it suffices
to multiply every component by exp(x₁). Each input term contributes on
one ray of multi-indices. The coefficients of overlapping rays add. -/
noncomputable section
namespace Stability.ExpList
open Plane Pad Power Euler Scalar Numeric Rates
variable {n : ℕ}

def times (q : QCode) (a : VectorCode n) : VectorCode n :=
  (Encodable.encode (mulQ q (Net.unpack a.1).1,mulQ q (Net.unpack a.1).2),
   fun i => mulQ q (a.2 i))

theorem times_pr (n : ℕ) : Primrec₂ (times (n := n)) := by
  have ha := Net.unpack_pr.comp (Primrec.fst.comp
    (Primrec.snd (α := QCode) (β := VectorCode n)))
  exact ((Primrec.encode.comp ((mulQ_pr.comp .fst (Primrec.fst.comp ha)).pair
    (mulQ_pr.comp .fst (Primrec.snd.comp ha)))).pair
    (tuple_pr fun i => mulQ_pr.comp .fst
      (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const i)))).to₂

theorem read_times (q : QCode) (a : VectorCode n) :
    Power.read (times q a) = val q • Power.read a := by
  ext i
  · fin_cases i <;> simp [Power.read,times,-Encodable.encode_prod_val]
  · simp [Power.read,times]

def shift (a : Multi n) (j : ℕ) : Multi n := ((a.1.1+j,a.1.2),a.2)

theorem shift_pr (n : ℕ) : Primrec₂ (shift (n := n)) :=
  (((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp .fst)) .snd).pair
    (Primrec.snd.comp (Primrec.fst.comp .fst))).pair (Primrec.snd.comp .fst)).to₂

def term (p : Multi n × VectorCode n) (k : Multi n) :=
  let j := k.1.1 - p.1.1.1
  if shift p.1 j = k then times (invQ (natQ j.factorial)) p.2 else Poly.zeroVec n

theorem term_pr (n : ℕ) : Primrec₂ (term (n := n)) := by
  have h := Primrec.fst (α := Multi n × VectorCode n) (β := Multi n)
  have j := Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.snd (α := Multi n × VectorCode n) (β := Multi n))))
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp h)))
  exact (Primrec.ite (Primrec.eq.comp ((shift_pr n).comp (Primrec.fst.comp h) j) .snd)
    ((times_pr n).comp (invQ_pr.comp (natQ_pr.comp (Plane.Taylor.factorial_pr.comp j)))
      (Primrec.snd.comp h)) (.const _)).to₂

def coeff (l : Poly.Table n) (k : Multi n) :=
  l.foldr (fun p v => Poly.plus (term p k) v) (Poly.zeroVec n)

theorem coeff_pr (n : ℕ) : Primrec₂ (coeff (n := n)) := by
  change Primrec (fun z : Poly.Table n × Multi n => coeff z.1 z.2)
  refine Primrec.list_foldr (h := fun (z : Poly.Table n × Multi n)
    (p : (Multi n × VectorCode n) × VectorCode n) => Poly.plus (term p.1 z.2) p.2)
    .fst (.const (Poly.zeroVec n)) ?_
  exact ((Poly.plus_pr n).comp ((term_pr n).comp (Primrec.fst.comp .snd)
    (Primrec.snd.comp .fst)) (Primrec.snd.comp .snd)).to₂

theorem shifted (p : Multi n × VectorCode n) (j : ℕ) :
    Power.read (term p (shift p.1 j)) = (j.factorial : ℝ)⁻¹ • Power.read p.2 := by
  simp [term,shift,read_times]

theorem other (p : Multi n × VectorCode n) {k : Multi n} (hk : k ∉ Set.range (shift p.1)) :
    Power.read (term p k) = 0 := by
  simp [term,show shift p.1 (k.1.1-p.1.1.1) ≠ k from fun h => hk ⟨_,h⟩]

theorem inj (a : Multi n) : Function.Injective (shift a) := by
  intro i j h
  simpa [shift] using h

theorem series (t : ℝ) : HasSum (fun j : ℕ => t^j / j.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem term_sum (p : Multi n × VectorCode n) (x : Space n) :
    HasSum (fun k => monomial x k • Power.read (term p k))
      (Real.exp (x.1 0) • (monomial x p.1 • Power.read p.2)) := by
  apply ((inj p.1).hasSum_iff _).mp
  · apply ((series (x.1 0)).smul_const (monomial x p.1 • Power.read p.2)).congr_fun
    intro j
    simp only [Function.comp_apply,shifted,smul_smul]
    congr 1
    unfold monomial shift
    dsimp
    rw [pow_add,div_eq_mul_inv]
    ring
  intro k hk
  simp [other p hk]

theorem term_norm (p : Multi n × VectorCode n) (R : ℕ) :
    HasSum (fun k => (R:ℝ)^degree k * ‖Power.read (term p k)‖)
      ((R:ℝ)^degree p.1 * ‖Power.read p.2‖ * Real.exp R) := by
  apply ((inj p.1).hasSum_iff _).mp
  · apply ((series R).mul_left ((R:ℝ)^degree p.1 * ‖Power.read p.2‖)).congr_fun
    intro j
    have h : degree (shift p.1 j) = degree p.1 + j := by
      simp only [degree,shift]
      omega
    simp only [Function.comp_apply,h,shifted,norm_smul,Real.norm_of_nonneg
      (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹),pow_add,div_eq_mul_inv]
    ring
  intro k hk
  simp [other p hk]

def transform (F : Space n → Space n) (x : Space n) := Real.exp (x.1 0) • F x

theorem represents (l : Poly.Table n) (x : Space n) :
    HasSum (fun k => monomial x k • Power.read (coeff l k)) (transform (Poly.eval l) x) := by
  induction l with
  | nil => simp [coeff,transform,Poly.eval]
  | cons p l ih =>
    simpa only [transform,Poly.eval,List.map_cons,List.sum_cons,coeff,List.foldr_cons,
      Poly.read_plus,smul_add] using (term_sum p x).add ih

end Stability.ExpList
