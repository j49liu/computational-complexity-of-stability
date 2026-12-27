import Stability.Section11.EndpointLists
import Stability.Section11.SturmSigns

/-! Rational polynomials in a varying number of real variables.
Each monomial stores its variables with repetitions. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

abbrev Env := ℕ → ℝ
abbrev Term := List ℕ × QCode
abbrev Row := List Term
abbrev Atom := Row × ℤ
abbrev Clause := List Atom
abbrev DNF := List Clause

def mono (ρ : Env) (m : Term) := (m.1.map ρ).prod * val m.2
def read (ρ : Env) (p : Row) := (p.map (mono ρ)).sum
def sat (ρ : Env) (g : Clause) := ∀ a ∈ g, sgn (read ρ a.1) = a.2
def holds (ρ : Env) (d : DNF) := ∃ g ∈ d, sat ρ g

variable (ρ : Env)

theorem read_nil : read ρ [] = 0 := by simp [read]
@[simp] theorem read_cons (a : Term) (l : Row) :
    read ρ (a::l) = mono ρ a + read ρ l := by simp [read]
@[simp] theorem read_add (a b : Row) : read ρ (a ++ b) = read ρ a + read ρ b := by
  simp [read]

def unit (a : QCode) : Row := [([],a)]
def ind (j : ℕ) : Row := [([j],natQ 1)]
def one := unit (natQ 1)

@[simp] theorem read_unit (q : QCode) : read ρ (unit q) = val q := by
  simp [unit,mono,read_nil]
@[simp] theorem read_ind (j : ℕ) : read ρ (ind j) = ρ j := by
  simp [ind,mono,read_nil]
@[simp] theorem read_one : read ρ one = 1 := by simp [one]

def mulTerm (a b : Term) : Term := (a.1 ++ b.1,mulQ a.2 b.2)
def mul (p q : Row) : Row := p.flatMap (fun a => q.map (mulTerm a))
def neg (p : Row) := mul (unit (negQ (natQ 1))) p

theorem mono_mul (a b : Term) : mono ρ (mulTerm a b) = mono ρ a * mono ρ b := by
  simp only [mono,mulTerm,List.map_append,List.prod_append]
  simp
  ring

@[simp] theorem read_mul (p q : Row) : read ρ (mul p q) = read ρ p * read ρ q := by
  have he (a : Term) : read ρ (q.map (mulTerm a)) = mono ρ a * read ρ q := by
    simp only [read,List.map_map,Function.comp_def,mono_mul,List.sum_map_mul_left]
  induction p with
  | nil => simp [mul,read_nil]
  | cons a l ih =>
    change read ρ (q.map _ ++ mul l q) = _
    rw [read_add,he,ih,read_cons,add_mul]

@[simp] theorem read_neg (p : Row) : read ρ (neg p) = -read ρ p := by
  simp [neg]

theorem unit_pr : Primrec unit :=
  Primrec.list_cons.comp ((Primrec.const []).pair .id) (.const [])

theorem ind_pr : Primrec ind :=
  Primrec.list_cons.comp ((Primrec.list_cons.comp .id (.const [])).pair
    (.const (natQ 1))) (.const [])

theorem mulTerm_pr : Primrec₂ mulTerm :=
  ((Primrec.list_append.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (mulQ_pr.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).to₂

theorem mul_pr : Primrec₂ mul :=
  Primrec.list_flatMap (g := fun z : Row × Row => fun a => z.2.map (mulTerm a)) .fst
    (Primrec.list_map (g := fun z => mulTerm z.2) (Primrec.snd.comp .fst)
      (mulTerm_pr.comp (Primrec.snd.comp .fst) .snd).to₂).to₂

theorem neg_pr : Primrec neg := mul_pr.comp (.const _) .id

@[simp] theorem sat_nil : sat ρ [] := by simp [sat]
@[simp] theorem sat_cons (a : Atom) (g : Clause) :
    sat ρ (a::g) ↔ sgn (read ρ a.1) = a.2 ∧ sat ρ g := by simp [sat]
@[simp] theorem sat_append (g h : Clause) :
    sat ρ (g ++ h) ↔ sat ρ g ∧ sat ρ h := by simp only [sat,List.mem_append]; grind

theorem signs (x : ℝ) : sgn x = -1 ∨ sgn x = 0 ∨ sgn x = 1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact .inl (sgn_neg h)
  · simp [h]
  · exact .inr (.inr (sgn_pos h))

@[simp] theorem sign_zero (x : ℝ) : sgn x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sgn_neg h,h.ne]
  · simp [h]
  · simp [sgn_pos h,h.ne']

@[simp] theorem sign_pos (x : ℝ) : sgn x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h|h|h
  · norm_num [sgn_neg h,h.not_gt]
  · simp [h]
  · simp [sgn_pos h,h]

end Stability.QE
