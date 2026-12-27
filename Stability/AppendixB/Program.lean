import Stability.AppendixB.Expansion
import Stability.Section11.ExpList
import Plane.Exact

/-! # An entire Taylor program for the pair of oscillators

Each queried multi-index determines the degree of the forcing and one
binomial coefficient. Multiplication by i acts on the pair of rational
numerators by a signed permutation. The clock and unforced rotation have
a fixed list of six monomials. -/
noncomputable section
namespace Stability.Resonance.Compiler
open Plane Pad Power Euler Scalar Numeric Complex
open Plane.Escape (coords)

/-- Rational real and imaginary parts of i^j. -/
def direction : ℕ → QCode × QCode :=
  Nat.rec (motive := fun _ => QCode × QCode) (natQ 1,natQ 0)
    (fun _ u => (negQ u.2,u.1))

theorem direction_pr : Primrec direction :=
  Primrec.nat_rec₁ _ ((negQ_pr.comp (Primrec.snd.comp .snd)).pair
    (Primrec.fst.comp .snd)).to₂

theorem direction_spec (j : ℕ) :
    val (direction j).1 = (I^j).re ∧ val (direction j).2 = (I^j).im := by
  induction j with
  | zero => simp [direction]
  | succ j ih =>
    change val (negQ (direction j).2) = _ ∧ val (direction j).1 = _
    simp [pow_succ,ih.1,ih.2]

def inject (u : QCode × QCode) : VectorCode 2 :=
  ((Poly.zeroVec 2).1, ![u.1,u.2])

theorem inject_pr : Primrec inject := by
  refine (Primrec.const _).pair (tuple_pr ?_)
  intro i
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.snd

theorem read_direction (j : ℕ) :
    Power.read (inject (direction j)) = Expansion.output (I^j) := by
  rw [Expansion.output_apply]
  refine Prod.ext ?_ ?_
  · change (Power.read (Poly.zeroVec 2)).1 = 0
    simp
  funext i
  fin_cases i
  · exact (direction_spec j).1
  · exact (direction_spec j).2

def magnitude (e : ℕ) (k : Multi 2) : QCode :=
  let m := k.1.1+k.1.2
  mulQ (invQ (natQ (denominator e (m-1)))) (natQ (m.choose k.1.1))

def forcing (e : ℕ) (k : Multi 2) : VectorCode 2 :=
  if Expansion.supported k then
    ExpList.times (magnitude e k) (inject (direction k.1.2))
  else Poly.zeroVec 2

theorem first_pr : Primrec fun k : Multi 2 => k.1.1 :=
  Primrec.fst.comp .fst

theorem second_pr : Primrec fun k : Multi 2 => k.1.2 :=
  Primrec.snd.comp .fst

theorem total_pr : Primrec fun k : Multi 2 => k.1.1+k.1.2 :=
  Primrec.nat_add.comp first_pr second_pr

theorem supported_pr : PrimrecPred Expansion.supported :=
  PrimrecPred.and (Primrec.eq.comp .snd (.const 0)) (Primrec.nat_lt.comp (.const 0) total_pr)

theorem magnitude_pr : Primrec₂ magnitude :=
  (mulQ_pr.comp (invQ_pr.comp (natQ_pr.comp (denominator_primrec.comp .fst
    ((Primrec.nat_sub.comp total_pr (.const 1)).comp .snd))))
    (natQ_pr.comp ((Jet.choose.comp total_pr first_pr).comp .snd))).to₂

theorem forcing_pr : Primrec₂ forcing :=
  Primrec.ite (supported_pr.comp .snd)
    ((ExpList.times_pr 2).comp magnitude_pr (inject_pr.comp (direction_pr.comp
      (second_pr.comp .snd)))) (.const _)

theorem read_forcing (e : ℕ) (k : Multi 2) :
    Power.read (forcing e k) = Expansion.output (Expansion.factor e k) := by
  by_cases h : Expansion.supported k
  · simp only [forcing,Expansion.factor,h,ite_true,ExpList.read_times,read_direction,
      ← map_smul,real_smul,magnitude,mul_val,inv_val,nat_val,ofReal_mul,
      ofReal_inv,ofReal_natCast,coefficient_exact,one_div]
  · simp [forcing,Expansion.factor,h]

/-- Coefficient vector for a point of the first plane. -/
def first (a b : QCode) : VectorCode 2 :=
  (Encodable.encode (a,b),fun _ => natQ 0)

theorem read_first (a b : QCode) :
    Power.read (first a b) = (![val a,val b],0) := by
  ext i
  · fin_cases i <;> simp [first,Power.read,-Encodable.encode_prod_val]
  · simp [first,Power.read]

theorem read_inject (a b : QCode) :
    Power.read (inject (a,b)) = (0,![val a,val b]) := by
  refine Prod.ext ?_ ?_
  · change (Power.read (Poly.zeroVec 2)).1 = 0
    simp
  funext i
  fin_cases i <;> rfl

/-- The first two coordinates carry i|z|²z and the last two carry iw. -/
def fixed : Poly.Table 2 :=
  [(((2,1),0), first (negQ (natQ 1)) (natQ 0)),
   (((0,3),0), first (negQ (natQ 1)) (natQ 0)),
   (((3,0),0), first (natQ 0) (natQ 1)),
   (((1,2),0), first (natQ 0) (natQ 1)),
   (((0,0),![0,1]), inject (negQ (natQ 1),natQ 0)),
   (((0,0),![1,0]), inject (natQ 0,natQ 1))]

theorem fixed_bound : Poly.bound fixed = 4 := by
  simp [Poly.bound,fixed,degree,Fin.sum_univ_two]

theorem fixed_value (z w : ℂ) :
    Poly.eval fixed (coords z,coords w) =
      (coords (I * ↑(‖z‖^2) * z),coords (I*w)) := by
  ext j <;> fin_cases j <;>
    simp [Poly.eval,fixed,read_first,read_inject,monomial,Fin.prod_univ_two,
      ← normSq_eq_norm_sq,normSq_apply] <;> ring


def chart : (ℂ × ℂ) ≃L[ℝ] Space 2 := coords.prodCongr coords

def oscillator (e : ℕ) (p : Space 2) := chart (family e (chart.symm p))

theorem split (e : ℕ) (p : Space 2) :
    oscillator e p = Poly.eval fixed p + Expansion.output
      (∑' n, coefficients (active e) n * (coords.symm p.1)^(n+1)) := by
  obtain ⟨⟨z,w⟩,rfl⟩ := chart.surjective p
  rw [oscillator,chart.symm_apply_apply]
  change (coords (I * ↑(‖z‖^2) * z),
    coords (I*w + ∑' n, coefficients (active e) n * z^(n+1))) =
      Poly.eval fixed (coords z,coords w) + Expansion.output
        (∑' n, coefficients (active e) n * (coords.symm (coords z))^(n+1))
  rw [fixed_value,coords.symm_apply_apply,Expansion.output_apply,map_add]
  exact Prod.ext (add_zero _).symm rfl

def coeff (e : ℕ) (k : Multi 2) := Poly.plus (Poly.coeff fixed k) (forcing e k)

theorem coeff_pr : Primrec₂ coeff :=
  (Poly.plus_pr 2).comp ((Poly.coeff_pr 2).comp (.const fixed) .snd) forcing_pr

theorem represents (e : ℕ) (p : Space 2) :
    HasSum (fun k => monomial p k • Power.read (coeff e k)) (oscillator e p) := by
  rw [split]
  apply ((Poly.represents fixed p).add (Expansion.represents e p)).congr_fun
  intro k
  rw [coeff,Poly.read_plus,read_forcing,smul_add]

/-- The common cutoff in all components also removes every fixed term. -/
def cutoff (R d : ℕ) := max 4 (4*R+d+1)

theorem cutoff_pr : Primrec₂ cutoff :=
  Primrec.nat_max.comp (.const 4) (Primrec.succ.comp cutoff_primrec)

theorem tail (e R d : ℕ) :
    AbsoluteTail (fun k => Power.read (coeff e k)) R d (cutoff R d) := by
  intro s hs
  have h := Expansion.tail e R d s (fun k hk => (max_le_iff.mp (hs k hk)).2)
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  have hb : Poly.bound fixed ≤ degree k := by
    rw [fixed_bound]
    exact (max_le_iff.mp (hs k hk)).1
  dsimp only
  rw [coeff,Poly.read_plus,Poly.beyond _ _ hb,zero_add,read_forcing]

def program : Program 2 where
  coeff e k v := coeff e k = v
  cutoff _ R d N := cutoff R d = N
  coeff_re := (Primrec.eq.comp
    (coeff_pr.comp .fst (Primrec.fst.comp .snd))
    (Primrec.snd.comp .snd)).computablePred.to_re
  cutoff_re := (Primrec.eq.comp
    (cutoff_pr.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

theorem name (e : ℕ) : ExactName program e (fun k => Power.read (coeff e k))
    (oscillator e) := by
  refine ⟨represents _,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N h
  exact h ▸ tail e R d

theorem zero (e : ℕ) (p : Space 2) : oscillator e p = 0 ↔ p = 0 := by
  simp [oscillator,family,equilibrium]

theorem compile : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, Accepts (f e) (oscillator e) := by
  obtain ⟨f,hf,h⟩ := Power.index program
  exact ⟨f,hf,fun e => ⟨(zero e 0).mpr rfl,_,h _ _ _ (name e)⟩⟩

end Stability.Resonance.Compiler
