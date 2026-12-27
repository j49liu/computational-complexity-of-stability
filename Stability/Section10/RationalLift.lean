import Stability.Section10.FiniteLift

/-! # Quadratic equations with rational coefficients

Each monomial of the input is replaced by one coordinate. In the
lifted equations only the products of two affine polynomials remain.
The theorem `realizes` identifies evaluation of the rational output
with the field used in the dynamical argument. -/
noncomputable section
namespace Stability.Moments.Polynomial
open MvPolynomial

abbrev Poly (ι : Type) := MvPolynomial ι ℚ

def read {ι : Type} (x : ι → ℝ) : Poly ι →+* ℝ := eval₂Hom (algebraMap ℚ ℝ) x

variable {ι : Type} [DecidableEq ι] {D : ℕ}

def variableOf (D : ℕ) (m : Multiset ι) : Poly (Coord ι D) :=
  if hn : m = 0 then 1 else if h : m.card ≤ D then X (coord m h hn) else 0

def linear (D : ℕ) (p : Poly ι) : Poly (Coord ι D) :=
  ∑ α ∈ p.support, C (p.coeff α) * variableOf D α.toMultiset

def value (f : ι → Poly ι) (Y : State ι D) (i : ι) := read Y (linear D (f i))

theorem read_variable (Y : State ι D) (m : Multiset ι) :
    read Y (variableOf D m) = extend Y m := by
  unfold variableOf extend
  split_ifs <;> simp [read]

theorem variable_degree (D : ℕ) (m : Multiset ι) :
    (variableOf D m).totalDegree ≤ 1 := by
  unfold variableOf
  split_ifs <;> simp

theorem linear_degree (D : ℕ) (p : Poly ι) : (linear D p).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro α _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact variable_degree _ _

theorem graph_extend (x : ι → ℝ) {m : Multiset ι} (hm : m.card ≤ D) :
    extend (graph D x) m = (m.map x).prod := by
  by_cases hn : m = 0
  · simp [hn]
  exact extend_coord _ (coord m hm hn)

theorem graph_value (x : ι → ℝ) {p : Poly ι} (hp : p.totalDegree ≤ D) :
    read (graph D x) (linear D p) = read x p := by
  change _ = eval₂ (algebraMap ℚ ℝ) x p
  rw [linear,map_sum,eval₂_eq]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hd : α.toMultiset.card ≤ D := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hα).trans hp
  rw [map_mul,read_variable,graph_extend x hd,Finset.prod_multiset_map_count]
  simp [read]

variable [Fintype ι]

def compile (D : ℕ) (f : ι → Poly ι) (m : Coord ι D) : Poly (Coord ι D) :=
  (∑ i, C (m.val.index.count i : ℚ) * (linear D (f i) + variableOf D {i}) *
    variableOf D (m.val.index.erase i)) - C (m.val.index.card : ℚ) * X m

theorem quadratic (D : ℕ) (f : ι → Poly ι) (m : Coord ι D) :
    (compile D f m).totalDegree ≤ 2 := by
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  · apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ (variable_degree _ _))
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_add ..).trans (max_le (linear_degree _ _) (variable_degree _ _))
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,totalDegree_X]
  decide

theorem realizes (f : ι → Poly ι) (Y : State ι D) :
    (fun m => read Y (compile D f m)) = field (value f) Y := by
  funext m
  simp only [compile,map_sub,map_sum,map_mul,map_add,read_variable,field,momentRhs,
    terms,Pi.add_apply,base,value,extend_coord]
  simp [read]

end Stability.Moments.Polynomial
