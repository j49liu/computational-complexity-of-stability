import Stability.Section01.Padding
import Stability.Section08.HomogeneousDegree
import Stability.Section10.MomentCoordinates

/-! # Multiplication by a new constant scalar coordinate

The new exponent is fixed across all terms. The added output coordinate
vanishes, so the scalar is constant along solutions. Restricting to
scalar one recovers the original field. -/
noncomputable section
namespace Stability.Uniform
open Plane Pad Power

variable {n d i : ℕ}

private def realCoordinate : Extra 1 ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0
      invFun := fun r _ => r
      left_inv := by
        intro v
        funext j
        fin_cases j
        rfl
      right_inv := fun _ => rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def flipSplit (n : ℕ) : Space (n+1) ≃L[ℝ] Space n × ℝ :=
  (Padding.split n).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr realCoordinate)

private def raise (r : ℕ) (k : Multi n) : Multi (n+1) := (k.1,Fin.cases r k.2)

private def frozenTerm (r : ℕ) (p : Multi n × VectorCode n) :=
  (raise r p.1,Padding.vector p.2)

def frozenIndex (n r i : ℕ) := Poly.encode ((Poly.decode n i).map (frozenTerm r))

theorem frozenIndex_pr (n r : ℕ) : Primrec (frozenIndex n r) := by
  have he : Primrec (raise (n := n) r) := by
    refine Primrec.fst.pair (tuple_pr ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact .const _
    | succ j =>
      change Primrec (fun p : Multi n => p.2 j)
      exact Primrec.fin_app.comp .snd (.const j)
  have ht : Primrec (frozenTerm (n := n) r) :=
    (he.comp .fst).pair (Primrec.snd.comp (Padding.term_pr n))
  have hm : Primrec (fun l : Poly.Table n => l.map (frozenTerm r)) :=
    Primrec.list_map (g := fun _ p => frozenTerm r p) .id (ht.comp .snd).to₂
  exact (Poly.encode_pr _).comp (hm.comp (Poly.decode_pr _))

private theorem frozen_monomial (r : ℕ) (x : Space (n+1)) (k : Multi n) :
    monomial x (raise r k) = x.2 0 ^ r * monomial (Padding.split n x).1 k := by
  change _ = x.2 0 ^ r * monomial (x.1,fun i : Fin n => x.2 i.succ) k
  simp [monomial,raise,Fin.prod_univ_succ]
  ring

private theorem frozen_map (r : ℕ) (l : Poly.Table n) (x : Space (n+1)) :
    Padding.split n (Poly.eval (l.map (frozenTerm r)) x) =
      (x.2 0 ^ r • Poly.eval l (Padding.split n x).1,0) := by
  induction l with
  | nil => simp [Poly.eval]; rfl
  | cons p l ih =>
    simp only [Poly.eval,List.map_cons,List.sum_cons,frozenTerm,map_add,map_smul,
      Padding.split_vector,frozen_monomial] at ih ⊢
    rw [ih]
    apply Prod.ext <;> simp [smul_add,mul_smul]

theorem frozen_formula (n r i : ℕ) (x : Space (n+1)) :
    flipSplit n (Poly.field (n+1) (frozenIndex n r i) x) =
      ((flipSplit n x).2 ^ r • Poly.field n i (flipSplit n x).1,(0 : ℝ)) := by
  rw [Poly.field,frozenIndex,Poly.decode_encode,flipSplit,ContinuousLinearEquiv.trans_apply,frozen_map]
  rfl

theorem frozen_homogeneous (r : ℕ) (h : Homogeneous d (Poly.field n i)) :
    Homogeneous (d+r) (Poly.field (n+1) (frozenIndex n r i)) := by
  intro c x
  apply (flipSplit n).injective
  rw [map_smul,frozen_formula,frozen_formula,map_smul]
  apply Prod.ext
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h c,smul_smul,pow_add,mul_pow]
    congr 1
    ring
  · simp

theorem frozen_print {n d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n d i → Homogeneous d (Poly.field n i) →
      Poly.Domain (n+1) (d+r) (g i) ∧ Homogeneous (d+r) (Poly.field (n+1) (g i)) ∧
      (ODE.LS (Poly.field (n+1) (g i)) ↔
        ODE.LS (fun p : Space n × ℝ => (p.2 ^ r • Poly.field n i p.1,(0 : ℝ)))) := by
  refine ⟨frozenIndex n r,frozenIndex_pr n r,fun i hi h => ⟨?_,frozen_homogeneous r h,?_⟩⟩
  · apply Poly.homogeneous_domain (Nat.add_pos_left hd r) (frozen_homogeneous r h)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (Poly.nonzero hi)
    refine ⟨(flipSplit n).symm (x,1),fun he => hx ?_⟩
    have hz := congrArg (flipSplit n) he
    rw [frozen_formula,ContinuousLinearEquiv.apply_symm_apply,map_zero,one_pow,one_smul] at hz
    exact congrArg Prod.fst hz
  · exact (Moments.coordinates (g := fun p : Space n × ℝ => (p.2 ^ r • Poly.field n i p.1,(0 : ℝ)))
      (flipSplit n) (frozen_formula n r i)).1

def flipIndex (n i : ℕ) := frozenIndex n 1 i

theorem flipIndex_pr (n : ℕ) : Primrec (flipIndex n) := frozenIndex_pr n 1

theorem flip_formula (n i : ℕ) (x : Space (n+1)) :
    flipSplit n (Poly.field (n+1) (flipIndex n i) x) =
      ((flipSplit n x).2 • Poly.field n i (flipSplit n x).1,(0 : ℝ)) := by
  simpa only [flipIndex, pow_one] using frozen_formula n 1 i x

theorem flip_homogeneous (h : Homogeneous d (Poly.field n i)) :
    Homogeneous (d+1) (Poly.field (n+1) (flipIndex n i)) :=
  frozen_homogeneous 1 h

theorem flip_print {n d : ℕ} (hd : 0 < d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n d i → Homogeneous d (Poly.field n i) →
      Poly.Domain (n+1) (d+1) (g i) ∧ Homogeneous (d+1) (Poly.field (n+1) (g i)) ∧
      (ODE.LS (Poly.field (n+1) (g i)) ↔
        ODE.LS (fun p : Space n × ℝ => (p.2 • Poly.field n i p.1,(0 : ℝ)))) := by
  simpa only [pow_one] using frozen_print (n := n) hd 1

end Stability.Uniform

