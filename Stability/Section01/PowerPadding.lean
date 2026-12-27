import Stability.Section01.Padding
import Stability.Section11.GaussianTransfer

/-!
# Padding with an arbitrary contracting odd power

This compiler uses one extra monomial. Its exponent can be chosen above
the prescribed jet order and below the exact degree.
-/

noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power Euler Scalar Numeric Rates
open Padding (expo)

variable {n d m : ℕ}

def variablePower (n m : ℕ) : Multi (n+1) :=
  ((0,0),Fin.cases m (fun _ => 0))

def minusOne (n : ℕ) : VectorCode (n+1) :=
  ((Poly.zeroVec n).1,Fin.cases (negQ (natQ 1)) (fun _ => natQ 0))

def extend (m : ℕ) (l : Poly.Table n) : Poly.Table (n+1) :=
  (variablePower n m,minusOne n) :: l.map Padding.term

def index (n m e : ℕ) := Poly.encode (extend m (Poly.decode n e))

theorem index_pr (n m : ℕ) : Primrec (index n m) := by
  have hm : Primrec (fun l : Poly.Table n => l.map Padding.term) :=
    Primrec.list_map (g := fun _ p => Padding.term p) .id ((Padding.term_pr n).comp .snd).to₂
  exact (Poly.encode_pr _).comp (Primrec.list_cons.comp (.const _) (hm.comp (Poly.decode_pr _)))

@[simp] theorem degree_power (n m : ℕ) : degree (variablePower n m) = m := by
  simp [variablePower,degree,Fin.sum_univ_succ]

@[simp] theorem monomial_power (m : ℕ) (x : Space (n+1)) :
    monomial x (variablePower n m) = (x.2 0)^m := by
  simp [variablePower,monomial,Fin.prod_univ_succ]

@[simp] theorem coefficient (n : ℕ) :
    Padding.split n (Power.read (minusOne n)) = (0,fun _ => -1) := by
  change ((Net.pt (minusOne n).1,fun i : Fin n => val ((minusOne n).2 i.succ)),
    fun _ : Fin 1 => val ((minusOne n).2 0)) = _
  ext i
  · fin_cases i <;> simp [minusOne,Poly.zeroVec,-Encodable.encode_prod_val]
  · simp [minusOne]
  · norm_num [minusOne]

theorem exact_degree {l : Poly.Table n} (hd : m < d) (h : Poly.ExactDegree d l) :
    Poly.ExactDegree d (extend m l) := by
  have skip (j : Multi (n+1)) (hj : m < degree j) :
      Poly.coeff (extend m l) j = Poly.coeff (l.map Padding.term) j := by
    have e : variablePower n m ≠ j := fun he => by rw [← he,degree_power] at hj; omega
    simp [extend,Poly.coeff,e]
  constructor
  · intro j hj
    rw [skip _ (lt_trans hd hj)]
    by_cases he : ∃ k, expo k = j
    · obtain ⟨k,rfl⟩ := he
      rw [Padding.expo_degree] at hj
      apply (Padding.split n).injective
      rw [Padding.coeff_map,h.1 k hj,map_zero]
      rfl
    · exact Padding.outside l (not_exists.mp he)
  obtain ⟨k,hk,hv⟩ := h.2
  refine ⟨expo k,by simpa,?_⟩
  rw [skip _ (by simpa [hk])]
  intro he
  have hc := Padding.coeff_map l k
  rw [he,map_zero] at hc
  exact hv (congrArg Prod.fst hc.symm)

def lift (m : ℕ) (F : Space n → Space n) (x : Space (n+1)) : Space (n+1) :=
  (Padding.split n).symm (F (Padding.split n x).1,fun _ => -((x.2 0)^m))

theorem realizes (n m e : ℕ) :
    Poly.field (n+1) (index n m e) = lift m (Poly.field n e) := by
  simp only [index,Poly.field,Poly.decode_encode]
  funext x
  apply (Padding.split n).injective
  rw [lift,ContinuousLinearEquiv.apply_symm_apply]
  have h := Padding.split_map (Poly.decode n e) x
  simp only [extend,Poly.eval,List.map_cons,List.sum_cons,map_add,map_smul,monomial_power,
    coefficient] at h ⊢
  rw [h]
  refine Prod.ext (by simp) (funext fun i => ?_)
  change x.2 0 ^ m * -1 + 0 = -(x.2 0 ^ m)
  ring

theorem valid {e : ℕ} (hm : 0 < m) (hd : m < d) (h : Poly.Domain n d e) :
    Poly.Domain (n+1) d (index n m e) := by
  constructor
  · rw [realizes,lift,map_zero]
    have hz : Poly.field n e 0 = 0 := h.1
    simp [hz,zero_pow hm.ne']
    rfl
  · rw [index,Poly.decode_encode]
    exact exact_degree hd h.2

theorem equilibrium {F : Space n → Space n} (hm : 0 < m) (h : ∀ x, F x = 0 ↔ x = 0)
    (x : Space (n+1)) : lift m F x = 0 ↔ x = 0 := by
  rw [lift,EmbeddingLike.map_eq_zero_iff]
  constructor
  · intro he
    have a : F (Padding.split n x).1 = 0 := congrArg Prod.fst he
    have b : -((x.2 0)^m) = 0 := congrFun (congrArg Prod.snd he) 0
    apply (Padding.split n).injective
    rw [map_zero]
    exact Prod.ext ((h _).mp a) (funext fun _ => eq_zero_of_pow_eq_zero (neg_eq_zero.mp b))
  · rintro rfl
    simp [h,zero_pow hm.ne']
    rfl

theorem radius_formula (x : Space n) :
    radius x ^ 2 = (x.1 0)^2 + ((x.1 1)^2 + ∑ j, (x.2 j)^2) := by
  rw [radius,Real.sq_sqrt (by positivity),Fin.sum_univ_succ,Fin.sum_univ_succ]
  change _ + (_ + ∑ i : Fin n, vec (x.1 0) (x.1 1) x.2 i.succ.succ ^ 2) = _
  simp [vec]
  rfl

theorem radius_split (x : Space (n+1)) :
    radius x ^ 2 = radius (Padding.split n x).1 ^ 2 + (x.2 0)^2 := by
  rw [radius_formula,radius_formula,Fin.sum_univ_succ]
  change _ = (x.1 0)^2 + ((x.1 1)^2 + ∑ j : Fin n, (x.2 j.succ)^2) + (x.2 0)^2
  ring

end Stability.PowerPadding
