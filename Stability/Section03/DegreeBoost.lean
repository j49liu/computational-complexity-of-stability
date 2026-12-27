import Stability.Section03.Degree

/-!
# Exact degree for both parities

Multiplication by (1+z₁) raises the degree of a nonzero polynomial field by
one. No test of the sign of that factor is needed for this algebraic step.
-/

noncomputable section
namespace Stability.Degree
open Plane Pad Power Euler Scalar Numeric Stability.Poly
variable {n d : ℕ}

def inc (k : Multi n) : Multi n := ((k.1.1+1,k.1.2),k.2)

theorem inc_inj : Function.Injective (inc (n := n)) := by
  rintro ⟨⟨a,b⟩,v⟩ ⟨⟨c,e⟩,w⟩
  simp [inc]

@[simp] theorem deg_inc (k : Multi n) : degree (inc k) = degree k + 1 := by
  simp [inc,degree]; omega

def bump (l : Table n) := l.map fun p => (inc p.1,p.2)

def step (l : Table n) := bump l ++ l

theorem step_pr (n : ℕ) : Primrec (step (n := n)) := by
  have hi : Primrec (inc (n := n)) :=
    ((Primrec.succ.comp (Primrec.fst.comp .fst)).pair (Primrec.snd.comp .fst)).pair .snd
  exact Primrec.list_append.comp
    (Primrec.list_map (g := fun (_ : Table n) (p : Multi n × VectorCode n) => (inc p.1,p.2)) .id
      (((hi.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂)) .id

theorem join_coeff (l m : Table n) (k : Multi n) :
    Power.read (coeff (l ++ m) k) = Power.read (coeff l k) + Power.read (coeff m k) := by
  induction l with
  | nil => simp [coeff]
  | cons p l ih =>
    by_cases h : p.1 = k <;> simp [coeff,h,add_assoc] at ih ⊢ <;> rw [ih]

theorem bump_coeff (l : Table n) (k : Multi n) :
    coeff (bump l) (inc k) = coeff l k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [coeff,bump,List.map_cons,List.foldr_cons,inc_inj.eq_iff] at ih ⊢
    rw [ih]

theorem bump_outside (l : Table n) {j : Multi n} (h : ∀ k, inc k ≠ j) :
    Power.read (coeff (bump l) j) = 0 := by
  induction l with
  | nil => simp [coeff,bump]
  | cons p l ih => simpa [coeff,bump,h] using ih

theorem step_degree {l : Table n} (h : ExactDegree d l) : ExactDegree (d+1) (step l) := by
  constructor
  · intro j hj
    rw [step,join_coeff,h.1 _ (by omega),add_zero]
    by_cases he : ∃ k, inc k = j
    · obtain ⟨k,rfl⟩ := he
      rw [deg_inc] at hj
      rw [bump_coeff]
      exact h.1 _ (by omega)
    · exact bump_outside l (not_exists.mp he)
  obtain ⟨k,hk,hn⟩ := h.2
  refine ⟨inc k,by rw [deg_inc,hk],?_⟩
  rw [step,join_coeff,h.1 _ (by rw [deg_inc,hk];omega),bump_coeff,add_zero]
  exact hn

theorem join_eval (l m : Table n) (x : Space n) :
    eval (l ++ m) x = eval l x + eval m x := by simp [eval]

theorem bump_eval (l : Table n) (x : Space n) :
    eval (bump l) x = x.1 0 • eval l x := by
  induction l with
  | nil => simp [eval,bump]
  | cons p l ih =>
    simp only [bump,eval,List.map_cons,List.sum_cons,smul_add,smul_smul] at ih ⊢
    rw [ih]
    congr 2
    simp [inc,monomial,pow_succ]
    ring

theorem step_eval (l : Table n) (x : Space n) :
    eval (step l) x = (1+x.1 0) • eval l x := by
  rw [step,join_eval,bump_eval,add_smul,one_smul,add_comm]

def raiseBy (l : Table n) (k : ℕ) := step^[k] l

theorem raise_pr (n : ℕ) : Primrec₂ (raiseBy (n := n)) :=
  Primrec.nat_iterate (h := fun _ => step) .snd .fst ((step_pr n).comp .snd).to₂

theorem raised {l : Table n} (h : ExactDegree d l) (k : ℕ) :
    ExactDegree (d+k) (raiseBy l k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [raiseBy,Function.iterate_succ_apply']
    exact step_degree ih

theorem raised_eval (l : Table n) (k : ℕ) (x : Space n) :
    eval (raiseBy l k) x = (1+x.1 0)^k • eval l x := by
  induction k with
  | zero => simp [raiseBy]
  | succ k ih =>
    rw [raiseBy,Function.iterate_succ_apply',step_eval]
    rw [← show raiseBy l k = step^[k] l from rfl,ih,smul_smul,pow_succ']

def adjust (d : ℕ) (l m : Table 2) := raiseBy l (d-top l) ++ m

theorem adjust_pr (d : ℕ) : Primrec₂ (adjust d) :=
  Primrec.list_append.comp ((raise_pr _).comp .fst
    (Primrec.nat_sub.comp (.const d) (top_pr.comp .fst))) .snd

theorem adjust_eval (d : ℕ) (l m : Table 2) (x : Space 2) :
    eval (adjust d l m) x = (1+x.1 0)^(d-top l) • eval l x + eval m x := by
  rw [adjust,join_eval,raised_eval]

theorem adjust_degree (l m : Table 2) (hl : eval l ≠ 0)
    (ha : bound l ≤ d) (hb : bound m ≤ d) : ExactDegree d (adjust d l m) := by
  have ht := computed l hl
  have hu : top l ≤ d := by
    obtain ⟨k,hk,hv⟩ := ht.2
    by_contra! hd
    exact hv (beyond _ _ (by omega))
  have he := raised ht (d-top l)
  rw [Nat.add_sub_of_le hu] at he
  constructor
  · intro k hk
    rw [adjust,join_coeff,he.1 _ hk,beyond m k (by omega),add_zero]
  obtain ⟨k,hk,hv⟩ := he.2
  refine ⟨k,hk,?_⟩
  rw [adjust,join_coeff,beyond m k (by omega),add_zero]
  exact hv

end Stability.Degree
