import Stability.Section10.FactorListsBlock

/-! # Accumulated coefficients under coordinate embeddings -/
noncomputable section
namespace Stability.Factor
open Plane Pad Power Euler Scalar Numeric Rates

variable {a b : ℕ}

def liftTerm (e : Multi a → Multi b) (v : VectorCode a → VectorCode b)
    (p : Multi a × VectorCode a) := (e p.1,v p.2)

theorem lift_pr {e : Multi a → Multi b} {v : VectorCode a → VectorCode b}
    (he : Primrec e) (hv : Primrec v) :
    Primrec (fun l : Poly.Table a => l.map (liftTerm e v)) :=
  Primrec.list_map (g := fun _ p => liftTerm e v p) .id
    ((he.comp (Primrec.fst.comp .snd)).pair (hv.comp (Primrec.snd.comp .snd))).to₂

theorem append_eval (s t : Poly.Table b) (x : Space b) :
    Poly.eval (s ++ t) x = Poly.eval s x + Poly.eval t x := by simp [Poly.eval]

theorem append_coeff (s t : Poly.Table b) (k : Multi b) :
    Power.read (Poly.coeff (s ++ t) k) =
      Power.read (Poly.coeff s k) + Power.read (Poly.coeff t k) := by
  induction s with
  | nil => simp [Poly.coeff]
  | cons p s ih =>
    by_cases h : p.1 = k <;> simp [Poly.coeff,h,add_assoc] at ih ⊢ <;> rw [ih]

variable {e : Multi a → Multi b} {v : VectorCode a → VectorCode b}

theorem outside (l : Poly.Table a) {k : Multi b} (h : ∀ j, e j ≠ k) :
    Power.read (Poly.coeff (l.map (liftTerm e v)) k) = 0 := by
  induction l with
  | nil => simp [Poly.coeff]
  | cons p l ih => simpa [Poly.coeff,liftTerm,h] using ih

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Space b ≃L[ℝ] E) (J : Space a →ₗ[ℝ] E)
    (hv : ∀ w, T (Power.read (v w)) = J (Power.read w))

include hv

theorem lift_eval {x : Space b} {y : Space a}
    (he : ∀ k, monomial x (e k) = monomial y k) (l : Poly.Table a) :
    T (Poly.eval (l.map (liftTerm e v)) x) = J (Poly.eval l y) := by
  induction l with
  | nil => simp [Poly.eval]
  | cons p l ih =>
    simp only [Poly.eval,List.map_cons,List.sum_cons,map_add,map_smul,liftTerm,he,hv] at ih ⊢
    rw [ih]

theorem lift_coeff (he : Function.Injective e) (l : Poly.Table a) (k : Multi a) :
    T (Power.read (Poly.coeff (l.map (liftTerm e v)) (e k))) =
      J (Power.read (Poly.coeff l k)) := by
  induction l with
  | nil => simp [Poly.coeff]
  | cons p l ih =>
    by_cases h : p.1 = k
    · simp only [Poly.coeff,List.map_cons,List.foldr_cons,liftTerm,h,ite_true,
        Poly.read_plus,map_add,hv] at ih ⊢
      rw [ih]
    · simpa [Poly.coeff,liftTerm,he.eq_iff,h] using ih

theorem upper_degree (he : Function.Injective e) (hd : ∀ k, degree (e k) = degree k)
    {l : Poly.Table a} {d : ℕ} (hl : Poly.ExactDegree d l) (k : Multi b) (hk : d < degree k) :
    Power.read (Poly.coeff (l.map (liftTerm e v)) k) = 0 := by
  by_cases h : ∃ j, e j = k
  · obtain ⟨j,rfl⟩ := h
    rw [hd] at hk
    apply T.injective
    rw [lift_coeff T J hv he,hl.1 j hk,map_zero,map_zero]
  · exact outside l (not_exists.mp h)

end Stability.Factor

