import Stability.Section10.Grouped

/-! # The finite dimensional moment field

Only nonempty multi-indices of order at most D are state coordinates.
The extension to arbitrary words serves to reuse the centering and
decay calculation. -/
noncomputable section
namespace Stability.Moments
open Plane Set

variable {ι : Type} [DecidableEq ι] {D : ℕ}

def coord (m : Multiset ι) (h : m.card ≤ D) (hn : m ≠ 0) : Coord ι D := ⟨⟨m,h⟩,hn⟩

def extend (Y : State ι D) (m : Multiset ι) :=
  if hn : m = 0 then 1 else if h : m.card ≤ D then Y (coord m h hn) else 0

@[simp] theorem constant (Y : State ι D) : extend Y 0 = 1 := by simp [extend]

theorem extend_coord (Y : State ι D) (m : Coord ι D) : extend Y m.val.index = Y m := by
  simp [extend,m.property,m.val.bound,coord]

def base (Y : State ι D) (i : ι) := extend Y {i}

def expand (Y : State ι D) : Data ι := words (extend Y)

theorem expand_nil (Y : State ι D) : expand Y [] = 1 := constant Y
theorem expand_singleton (Y : State ι D) (i : ι) : expand Y [i] = base Y i := rfl

def graph (D : ℕ) (x : ι → ℝ) : State ι D := fun m => (m.val.index.map x).prod

theorem graph_iff {Y : State ι D} {x : ι → ℝ} :
    OnGraph D (expand Y) x ↔ Y = graph D x := by
  constructor
  · intro h
    funext m
    have he := h m.val.index.toList (by rw [Multiset.length_toList]; exact m.val.bound)
    simpa only [expand,words,Multiset.coe_toList,extend_coord,monomial,Multiset.prod_map_toList,graph]
      using he
  rintro rfl w hw
  cases w with
  | nil => simp [expand_nil,monomial]
  | cons i w =>
    have hm : ((i :: w : List ι) : Multiset ι).card ≤ D := hw
    have hn : ((i :: w : List ι) : Multiset ι) ≠ 0 := Multiset.card_pos.mp
      (show 0 < (i :: w).length by simp)
    rw [expand,words,show extend (graph D x) (i :: w) = graph D x (coord _ hm hn)
      from extend_coord _ (coord _ hm hn)]
    rfl

def error (Y : State ι D) (m : Coord ι D) :=
  translate (-base Y) (extend Y) m.val.index

theorem error_single (Y : State ι D) (i : ι) :
    translate (-base Y) (extend Y) {i} = 0 := by
  have he := congrFun (words_translate (-base Y) (extend Y)) [i]
  change translate (-base Y) (extend Y) {i} =
    extend Y {i} + -base Y i * extend Y 0 at he
  rw [he,constant,base]
  ring

variable [Fintype ι]

/-- The summed expression indexed by all i uses automatic zero
coefficients when i does not occur. -/
def field (L : State ι D → ι → ℝ) (Y : State ι D) (m : Coord ι D) :=
  momentRhs (L Y + base Y) (extend Y) m.val.index

variable {L : State ι D → ι → ℝ} {Y₀ : State ι D} {Y : ℝ → State ι D}

theorem derivative (h : ODE.Solves (field L) Y₀ Y) {t : ℝ} (ht : 0 ≤ t)
    (w : List ι) (hw : w.length ≤ D) :
    HasDerivWithinAt (fun s => expand (Y s) w)
      (rhs (L (Y t) + base (Y t)) (expand (Y t)) w) (Ici 0) t := by
  cases w with
  | nil => simpa only [rhs,expand_nil] using hasDerivWithinAt_const t (Ici (0:ℝ)) (1:ℝ)
  | cons i w =>
    let m := coord ((i :: w : List ι) : Multiset ι) (D := D) hw
      (Multiset.card_pos.mp (show 0 < (i :: w).length by simp))
    have hd := hasDerivWithinAt_pi.mp (h.2 t ht) m
    have he (s : ℝ) : expand (Y s) (i::w) = Y s m := extend_coord _ m
    simp only [he]
    rw [expand,grouped]
    exact hd

theorem lifted (hD : 1 ≤ D) (h : ODE.Solves (field L) Y₀ Y) :
    Lifted D (fun t => expand (Y t)) (fun t => base (Y t)) (fun t => L (Y t)) := by
  refine ⟨fun _ _ => expand_nil _,?_,fun w hw t ht => derivative h ht w hw⟩
  intro i t ht
  have hd := derivative h ht [i] hD
  simpa [rhs,expand_nil,expand_singleton] using hd

theorem error_decay (hD : 1 ≤ D) (h : ODE.Solves (field L) Y₀ Y)
    {t : ℝ} (ht : 0 ≤ t) (m : Coord ι D) :
    error (Y t) m = Real.exp (-(m.val.index.card:ℝ) * t) * error Y₀ m := by
  have he := (lifted hD h).decay m.val.index.toList
    (by rw [Multiset.length_toList]; exact m.val.bound) ht
  rw [Multiset.length_toList] at he
  simpa only [error,translate,centered,expand,h.1] using he

theorem invariant_graph (hD : 1 ≤ D) (h : ODE.Solves (field L) Y₀ Y)
    (h₀ : Y₀ = graph D (base Y₀)) {t : ℝ} (ht : 0 ≤ t) :
    Y t = graph D (base (Y t)) :=
  graph_iff.mp ((lifted hD h).invariant (graph_iff.mpr (by rw [h.1]; exact h₀)) ht)

/-- Every return of the actual finite dimensional system occurs on the
monomial graph, including a return of a constant trajectory. -/
theorem return_graph (hD : 1 ≤ D) (h : ODE.Solves (field L) Y₀ Y)
    {T : ℝ} (ht : 0 < T) (hy : Y T = Y₀) : Y₀ = graph D (base Y₀) := by
  have he := (lifted hD h).return_on_graph ht (by simp [hy,h.1]) (by simp [hy,h.1])
  simpa [h.1] using graph_iff.mp he

end Stability.Moments
