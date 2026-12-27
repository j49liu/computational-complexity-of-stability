import Stability.Section02.Polynomial

/-!
# Effective degree after cancellation

The list can contain a monomial more than once. The fold visits each
exponent in the original list but tests its total rational coefficient.
-/

noncomputable section
namespace Stability.Degree
open Plane Pad Power Euler Scalar Numeric Stability.Poly

def Zero (a : QCode) := a.1 = a.2.1

theorem zero_iff (a : QCode) : Zero a ↔ val a = 0 := by
  have h : (a.2.2:ℝ) + 1 ≠ 0 := by positivity
  simp [Zero,val,div_eq_zero_iff,h,sub_eq_zero]

theorem zero_pr : PrimrecPred Zero :=
  Primrec.eq.comp .fst (Primrec.fst.comp .snd)

def Vanishes (v : VectorCode 2) := Zero (Net.unpack v.1).1 ∧
  Zero (Net.unpack v.1).2 ∧ Zero (v.2 0) ∧ Zero (v.2 1)

instance (v : VectorCode 2) : Decidable (Vanishes v) := by
  unfold Vanishes Zero
  infer_instance

theorem vanishes_pr : PrimrecPred Vanishes :=
  PrimrecPred.and (zero_pr.comp (Primrec.fst.comp (Net.unpack_pr.comp .fst)))
    (PrimrecPred.and (zero_pr.comp (Primrec.snd.comp (Net.unpack_pr.comp .fst)))
      (PrimrecPred.and (zero_pr.comp (Primrec.fin_app.comp .snd (.const 0)))
        (zero_pr.comp (Primrec.fin_app.comp .snd (.const 1)))))

theorem vanishes_iff (v : VectorCode 2) : Vanishes v ↔ Power.read v = 0 := by
  simp only [Vanishes,zero_iff]
  constructor
  · rintro ⟨a,b,c,d⟩
    ext i <;> fin_cases i <;> simp [Power.read,Net.pt,a,b,c,d]
  · intro h
    exact ⟨congrFun (congrArg Prod.fst h) 0,congrFun (congrArg Prod.fst h) 1,
      congrFun (congrArg Prod.snd h) 0,congrFun (congrArg Prod.snd h) 1⟩

def scan (l s : Table 2) : ℕ :=
  s.foldr (fun p m => if Vanishes (coeff l p.1) then m else max (degree p.1) m) 0

def top (l : Table 2) := scan l l

theorem top_pr : Primrec top := by
  refine Primrec.list_foldr (h := fun (l : Table 2) (p : (Multi 2 × VectorCode 2) × ℕ) =>
    if Vanishes (coeff l p.1.1) then p.2 else max (degree p.1.1) p.2) .id (.const 0) ?_
  have hk : Primrec (fun z : Table 2 × (Multi 2 × VectorCode 2) × ℕ => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp .snd)
  exact (Primrec.ite (vanishes_pr.comp ((coeff_pr _).comp .fst hk)) (Primrec.snd.comp .snd)
    (Primrec.nat_max.comp ((degree_pr _).comp hk) (Primrec.snd.comp .snd))).to₂

variable {n : ℕ}

theorem occurs (l : Table n) (k : Multi n) (h : Power.read (coeff l k) ≠ 0) :
    ∃ v, (k,v) ∈ l := by
  induction l with
  | nil => simp [coeff] at h
  | cons p l ih =>
    by_cases he : p.1 = k
    · subst k; exact ⟨p.2,List.mem_cons_self⟩
    obtain ⟨v,hv⟩ := ih (by simpa [coeff,he] using h)
    exact ⟨v,List.mem_cons_of_mem _ hv⟩

theorem upper (l : Table 2) (k : Multi 2) (h : Power.read (coeff l k) ≠ 0) :
    degree k ≤ top l := by
  obtain ⟨v,hv⟩ := occurs _ _ h
  suffices ∀ s, (k,v) ∈ s → degree k ≤ scan l s from this l hv
  intro s
  induction s with
  | nil => simp
  | cons p s ih =>
    intro hs
    change degree k ≤ if Vanishes (coeff l p.1) then scan l s else max (degree p.1) (scan l s)
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [vanishes_iff,h]
    split
    · exact ih hs
    · exact le_max_of_le_right (ih hs)

theorem attained (l : Table 2) (s : Table 2) :
    scan l s = 0 ∨ ∃ k, degree k = scan l s ∧ Power.read (coeff l k) ≠ 0 := by
  induction s with
  | nil => exact .inl rfl
  | cons p s ih =>
    rw [show scan l (p::s) = if Vanishes (coeff l p.1) then scan l s
        else max (degree p.1) (scan l s) from rfl]
    split
    · exact ih
    · rename_i h
      by_cases he : degree p.1 ≤ scan l s
      · rw [max_eq_right he]; exact ih
      rw [max_eq_left (le_of_not_ge he)]
      exact .inr ⟨_,rfl,mt (vanishes_iff _).mpr h⟩

theorem computed (l : Table 2) (h : eval l ≠ 0) : ExactDegree (top l) l := by
  refine ⟨fun k hk => by_contra fun hv => hk.not_ge (upper l k hv),?_⟩
  rcases attained l l with h₀ | he
  · obtain ⟨k,hk⟩ : ∃ k, Power.read (coeff l k) ≠ 0 := by
      by_contra! hx
      apply h
      funext x
      have ht := represents l x
      simp only [hx,smul_zero] at ht
      exact ht.unique hasSum_zero
    exact ⟨k,le_antisymm (upper _ _ hk) (by rw [top,h₀]; omega),hk⟩
  · exact he

end Stability.Degree
