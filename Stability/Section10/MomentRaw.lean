import Stability.Section10.RationalLift
import Stability.Section11.QEScalar

/-! Rational polynomials encoded by lists of variable indices. The same
list codes work in every dimension. Missing rows and variables outside
the input dimension have value zero. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open MvPolynomial Scalar.Numeric

abbrev rational := Endpoint.Code.rat

@[simp] theorem rational_nat (a : ℕ) : rational (natQ a) = a := by
  simp [rational,Endpoint.Code.rat,natQ]

@[simp] theorem rational_neg (q : QCode) : rational (negQ q) = -rational q := by
  apply Rat.cast_injective (α := ℝ)
  simp [rational]

def atom (n i : ℕ) : Poly (Fin n) := if h : i < n then X ⟨i,h⟩ else 0

def word (n : ℕ) (w : List ℕ) : Poly (Fin n) := (w.map (atom n)).prod

def poly (n : ℕ) (p : QE.Row) : Poly (Fin n) :=
  (p.map fun a => C (rational a.2) * word n a.1).sum

def field (n : ℕ) (p : List QE.Row) (i : Fin n) := poly n (p[i.val]?.getD [])

@[simp] theorem atom_val {n : ℕ} (i : Fin n) : atom n i.val = X i := by
  simp [atom,i.isLt]

theorem atom_lt {n i : ℕ} (hi : i < n) : atom n i = X ⟨i,hi⟩ := by simp [atom,hi]

theorem atom_ge {n i : ℕ} (hi : n ≤ i) : atom n i = 0 := by simp [atom,not_lt.mpr hi]

@[simp] theorem word_nil (n : ℕ) : word n [] = 1 := by simp [word]

@[simp] theorem word_cons (n i : ℕ) (w : List ℕ) :
    word n (i :: w) = atom n i * word n w := by simp [word]

@[simp] theorem word_append (n : ℕ) (v w : List ℕ) :
    word n (v ++ w) = word n v * word n w := by simp [word]

theorem word_invalid {n i : ℕ} {w : List ℕ} (hi : i ∈ w) (hn : n ≤ i) :
    word n w = 0 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
  simp [atom_ge hn]

theorem word_monomial {n : ℕ} {w : List ℕ} (hw : ∀ i ∈ w, i < n) :
    ∃ m : Multiset (Fin n), m.map Fin.val = ↑w ∧ word n w = MvPolynomial.monomial (Multiset.toFinsupp m) 1 := by
  induction w with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons i w ih =>
    obtain ⟨m,hm,he⟩ := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hi := hw i List.mem_cons_self
    refine ⟨{⟨i,hi⟩} + m,?_,?_⟩
    · simp [hm]
    rw [word_cons,atom_lt hi,he,map_add,Multiset.toFinsupp_singleton,X,MvPolynomial.monomial_mul_monomial,one_mul]

@[simp] theorem poly_nil (n : ℕ) : poly n [] = 0 := by simp [poly]

@[simp] theorem poly_cons (n : ℕ) (w : List ℕ) (q : QCode) (p : QE.Row) :
    poly n ((w,q) :: p) = C (rational q) * word n w + poly n p := by simp [poly]

@[simp] theorem poly_append (n : ℕ) (p r : QE.Row) :
    poly n (p ++ r) = poly n p + poly n r := by simp [poly]

@[simp] theorem poly_mul (n : ℕ) (p r : QE.Row) :
    poly n (QE.mul p r) = poly n p * poly n r := by
  have h (w : List ℕ) (q : QCode) :
      poly n (r.map (QE.mulTerm (w,q))) = C (rational q) * word n w * poly n r := by
    induction r with
    | nil => simp
    | cons a r ih =>
      rcases a with ⟨v,c⟩
      rw [List.map_cons,poly_cons n v c,mul_add,← ih]
      simp only [QE.mulTerm,poly_cons,word_append,rational,Endpoint.Code.rat_mul,map_mul]
      ring
  induction p with
  | nil => simp [QE.mul]
  | cons a p ih =>
    rcases a with ⟨w,q⟩
    change poly n (r.map (QE.mulTerm (w,q)) ++ QE.mul p r) = _
    rw [poly_append,h,ih,poly_cons,add_mul]

@[simp] theorem poly_unit (n : ℕ) (q : QCode) : poly n (QE.unit q) = C (rational q) := by
  simp [QE.unit]

@[simp] theorem poly_ind (n i : ℕ) : poly n (QE.ind i) = atom n i := by
  simp [QE.ind]

@[simp] theorem poly_one (n : ℕ) : poly n QE.one = 1 := by simp [QE.one]

@[simp] theorem poly_neg (n : ℕ) (p : QE.Row) : poly n (QE.neg p) = -poly n p := by
  simp [QE.neg]

theorem poly_surjective (n : ℕ) : Function.Surjective (poly n) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨q,hq⟩ := Endpoint.Code.rat_onto c
    exact ⟨QE.unit q,by rw [poly_unit,rational,hq]⟩
  | add P R hp hr =>
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨r,rfl⟩ := hr
    exact ⟨p ++ r,poly_append n p r⟩
  | mul_X P i hp =>
    obtain ⟨p,rfl⟩ := hp
    exact ⟨QE.mul p (QE.ind i.val),by simp⟩

@[simp] theorem field_ofFn {n : ℕ} (p : Fin n → QE.Row) (i : Fin n) :
    field n (List.ofFn p) i = poly n (p i) := by
  simp [field,i.isLt]

theorem field_surjective (n : ℕ) : Function.Surjective (field n) := by
  intro F
  choose p hp using fun i => poly_surjective n (F i)
  exact ⟨List.ofFn p,funext fun i => (field_ofFn p i).trans (hp i)⟩

/-- Extend the finite tuple by zero outside its domain. -/
def env {n : ℕ} (x : Fin n → ℝ) : QE.Env := fun i => if h : i < n then x ⟨i,h⟩ else 0

theorem read_word {n : ℕ} (x : Fin n → ℝ) (w : List ℕ) :
    read x (word n w) = (w.map (env x)).prod := by
  have ha (i : ℕ) : read x (atom n i) = env x i := by
    unfold env atom
    split <;> simp [read]
  induction w with
  | nil => simp
  | cons i w ih => rw [word_cons,map_mul,ha,ih,List.map_cons,List.prod_cons]

theorem read_poly {n : ℕ} (x : Fin n → ℝ) (p : QE.Row) :
    read x (poly n p) = QE.read (env x) p := by
  induction p with
  | nil => simp [QE.read_nil]
  | cons a p ih =>
    rcases a with ⟨w,q⟩
    rw [poly_cons,map_add,map_mul,read_word,ih,QE.read_cons]
    simp [read,rational,QE.mono,mul_comm]

end Stability.Moments.Polynomial.Raw
