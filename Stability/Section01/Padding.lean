import Stability.Section01.Main
import Plane.CubeConjugacy
import Plane.PadStability

/-!
# Exact degree and dimension padding

For the classifications without extra jet promises, one linear contracting
coordinate suffices. All three tests use the same primitive recursive
transformation on polynomial lists. The degree proof compares accumulated
coefficients, so it also covers cancellation among repeated entries.
-/

noncomputable section
namespace Stability.Padding
open Plane Pad Power Euler Scalar Numeric Rates

variable {n d : ℕ}

def split (n : ℕ) : Space (n+1) ≃L[ℝ] Space n × Extra 1 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ((x.1,fun i => x.2 i.succ),fun _ => x.2 0)
      invFun := fun x => (x.1.1,Fin.cases (x.2 0) x.1.2)
      left_inv := by
        intro x
        refine Prod.ext rfl ?_
        funext i
        cases i using Fin.cases <;> simp
      right_inv := by
        intro x
        refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
        · simp
        · fin_cases i; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def expo (k : Multi n) : Multi (n+1) := (k.1,Fin.cases 0 k.2)

def vector (v : VectorCode n) : VectorCode (n+1) := (v.1,Fin.cases (natQ 0) v.2)

def term (p : Multi n × VectorCode n) := (expo p.1,vector p.2)

def sink (n : ℕ) : VectorCode (n+1) :=
  ((Poly.zeroVec n).1,Fin.cases (negQ (natQ 10)) (fun _ => natQ 0))

def extend (l : Poly.Table n) : Poly.Table (n+1) :=
  (Power.unit 0,sink n) :: l.map term

def index (n e : ℕ) := Poly.encode (extend (Poly.decode n e))

theorem term_pr (n : ℕ) : Primrec (term (n := n)) := by
  refine ((Primrec.fst.comp .fst).pair (tuple_pr ?_)).pair
    ((Primrec.fst.comp .snd).pair (tuple_pr ?_))
  · intro i
    cases i using Fin.cases with
    | zero => exact .const _
    | succ j =>
      change Primrec (fun p : Multi n × VectorCode n => p.1.2 j)
      exact Primrec.fin_app.comp (Primrec.snd.comp .fst) (.const j)
  · intro i
    cases i using Fin.cases with
    | zero => exact .const _
    | succ j =>
      change Primrec (fun p : Multi n × VectorCode n => p.2.2 j)
      exact Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const j)

theorem index_pr (n : ℕ) : Primrec (index n) := by
  have hm : Primrec (fun l : Poly.Table n => l.map term) :=
    Primrec.list_map (g := fun _ p => term p) .id ((term_pr n).comp .snd).to₂
  exact (Poly.encode_pr _).comp (Primrec.list_cons.comp (.const _) (hm.comp (Poly.decode_pr _)))

theorem expo_inj : Function.Injective (expo (n := n)) := by
  intro x y h
  refine Prod.ext (show (expo x).1 = (expo y).1 from congrArg Prod.fst h) (funext fun i => ?_)
  simpa [expo] using congrFun (congrArg Prod.snd h) i.succ

@[simp] theorem expo_degree (k : Multi n) : degree (expo k) = degree k := by
  simp [degree,expo,Fin.sum_univ_succ]

@[simp] theorem expo_monomial (k : Multi n) (x : Space (n+1)) :
    monomial x (expo k) = monomial (split n x).1 k := by
  change _ = monomial (x.1,fun i : Fin n => x.2 i.succ) k
  simp [monomial,expo,Fin.prod_univ_succ]

@[simp] theorem split_vector (v : VectorCode n) :
    split n (Power.read (vector v)) = (Power.read v,0) := by
  change ((_,fun i : Fin n => val ((vector v).2 i.succ)),
    fun _ : Fin 1 => val ((vector v).2 0)) = _
  simp [vector,Power.read]
  rfl

@[simp] theorem split_sink (n : ℕ) :
    split n (Power.read (sink n)) = (0,fun _ => -10) := by
  change ((Net.pt (sink n).1,fun i : Fin n => val ((sink n).2 i.succ)),
    fun _ : Fin 1 => val ((sink n).2 0)) = _
  ext i
  · fin_cases i <;> simp [sink,Poly.zeroVec,-Encodable.encode_prod_val]
  · simp [sink]
  · norm_num [sink]

theorem split_map (l : Poly.Table n) (x : Space (n+1)) :
    split n (Poly.eval (l.map term) x) = (Poly.eval l (split n x).1,0) := by
  induction l with
  | nil => simp [Poly.eval]; rfl
  | cons p l ih =>
    simp only [Poly.eval,List.map_cons,List.sum_cons,map_add,map_smul,term,expo_monomial,
      split_vector] at ih ⊢
    rw [ih]
    exact Prod.ext rfl (by simp)

theorem conjugate (l : Poly.Table n) (x : Space (n+1)) :
    split n (Poly.eval (extend l) x) = Pad.field 1 (Poly.eval l) (split n x) := by
  have h := split_map l x
  simp only [extend,Poly.eval,List.map_cons,List.sum_cons,map_add,map_smul,unit_monomial,
    split_sink] at h ⊢
  rw [h]
  apply Prod.ext
  · simp [Pad.field,Poly.eval]
  · funext i
    change x.2 0 * -10 + 0 = -10 * x.2 0
    ring

theorem coeff_map (l : Poly.Table n) (k : Multi n) :
    split n (Power.read (Poly.coeff (l.map term) (expo k))) =
      (Power.read (Poly.coeff l k),0) := by
  induction l with
  | nil => simp [Poly.coeff]; rfl
  | cons p l ih =>
    by_cases h : p.1 = k
    · simp only [Poly.coeff,List.map_cons,List.foldr_cons,term,h,ite_true,Poly.read_plus,
        map_add,split_vector] at ih ⊢
      rw [ih]
      exact Prod.ext rfl (by simp)
    · simpa [Poly.coeff,term,expo_inj.eq_iff,h] using ih

theorem outside (l : Poly.Table n) {j : Multi (n+1)} (h : ∀ k, expo k ≠ j) :
    Power.read (Poly.coeff (l.map term) j) = 0 := by
  induction l with
  | nil => simp [Poly.coeff]
  | cons p l ih => simpa [Poly.coeff,term,h] using ih

theorem degree_exact {l : Poly.Table n} (hd : 1 < d) (h : Poly.ExactDegree d l) :
    Poly.ExactDegree d (extend l) := by
  have skip (j : Multi (n+1)) (hj : 1 < degree j) :
      Poly.coeff (extend l) j = Poly.coeff (l.map term) j := by
    have e : Power.unit 0 ≠ j := fun he => by rw [← he,unit_degree] at hj; omega
    simp [extend,Poly.coeff,e]
  constructor
  · intro j hj
    rw [skip _ (lt_trans hd hj)]
    by_cases he : ∃ k, expo k = j
    · obtain ⟨k,rfl⟩ := he
      rw [expo_degree] at hj
      apply (split n).injective
      rw [coeff_map,h.1 k hj,map_zero]
      rfl
    · exact outside l (not_exists.mp he)
  obtain ⟨k,hk,hv⟩ := h.2
  refine ⟨expo k,by simpa,?_⟩
  rw [skip _ (by simpa [hk])]
  intro he
  have hc := coeff_map l k
  rw [he,map_zero] at hc
  exact hv (congrArg Prod.fst hc.symm)

end Stability.Padding
