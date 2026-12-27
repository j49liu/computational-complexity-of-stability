import Stability.Section06.PeriodRegularForms

/-! # A polynomial chart field satisfying the two transport equations

No rank hypothesis is needed for tangency. The square of the common
denominator is strictly positive on the entire rational chart. Thus
the determinant of the original rows controls the sign of the cleared
field against every longitudinal covector.
-/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Matrix Filter Topology Set

variable {S : Set U} {F : U → Z} {X Y D : Poly} {H : Fin 3 → Poly}

theorem Valid.of_quotients (hs : IsOpen S) (d : Poly) (p : Output → Poly)
    (hq : ∀ x ∈ S, OnCurves (F x) ∧ F x ∈ Surface ∧ read d x ≠ 0 ∧
      ∀ j, F x j * read d x = read (p j) x) : Valid S F := by
  refine ⟨fun j => ⟨p j,d,?_⟩,fun x hx => (hq x hx).1,fun x hx => (hq x hx).2.1⟩
  intro x hx
  filter_upwards [hs.eventually_mem hx] with y hy
  exact ⟨(hq y hy).2.2.1,(hq y hy).2.2.2 j⟩

def normal (s : State) : U := row (omega₁ s) ⨯₃ row (omega₂ s)

def determinant (s : State) (l : Form) :=
  Matrix.det ![row l,row (omega₁ s),row (omega₂ s)]

def boost (R W : Poly) (H : Fin 3 → Poly) (i : Fin 3) :=
  (R^2+W^2)^2 * H i

theorem eval_boost (R W : Poly) (H : Fin 3 → Poly) (x : U) :
    eval (boost R W H) x = ‖Cross.marker R W x‖^4 • eval H x := by
  have h : ‖Cross.marker R W x‖^4 = read ((R^2+W^2)^2) x := by
    rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,Complex.sq_norm,Complex.normSq_apply]
    simp [Cross.marker,read,pow_two]
  rw [h]
  funext i
  simp [boost,read,eval]

structure Cleared (S : Set U) (F : U → Z) (X Y D : Poly) (H : Fin 3 → Poly) : Prop where
  valid : Valid S F
  denominator : ∀ x ∈ S, read D x ≠ 0
  value : ∀ x ∈ S, eval H x = read D x ^ 2 • normal (state F (read X) (read Y) x)

theorem Valid.clear_field (h : Valid S F) (X Y : Poly) :
    ∃ (D : Poly) (H : Fin 3 → Poly), Cleared S F X Y D H := by
  let s := state F (read X) (read Y)
  obtain ⟨D,H,_,_,_,hk,_,_,hv⟩ := polynomial_cross (fun x => omega₁ (s x))
    (fun x => omega₂ (s x)) (fun i => (h.regular_rows X Y i).1)
    (fun i => (h.regular_rows X Y i).2) 1 0
  exact ⟨D,H,h,fun x hx => (hv x (hk hx)).1,fun x hx => (hv x (hk hx)).2.1⟩

namespace Cleared
variable (h : Cleared S F X Y D H) (R W : Poly) {x : U}

include h

theorem boosted (hx : x ∈ S) :
    eval (boost R W H) x = (‖Cross.marker R W x‖^4 * read D x ^ 2) •
      normal (state F (read X) (read Y) x) := by
  rw [eval_boost,h.value x hx,smul_smul]

theorem oriented (hx : x ∈ S) (l : Form) :
    l (eval H x) = read D x ^ 2 * determinant (state F (read X) (read Y) x) l :=
  (Cross.tangent (h.value x hx)).2.2 l

theorem positive (hx : x ∈ S) (l : Form)
    (hp : 0 < determinant (state F (read X) (read Y) x) l) :
    0 < l (eval H x) ∧ (Cross.marker R W x ≠ 0 →
      0 < l (eval (boost R W H) x) ∧ eval (boost R W H) x ≠ 0) := by
  have hn : 0 < l (eval H x) := by
    rw [h.oriented hx l]
    exact mul_pos (sq_pos_of_ne_zero (h.denominator x hx)) hp
  refine ⟨hn,fun hq => ?_⟩
  have hh : 0 < l (eval (boost R W H) x) := by
    rw [eval_boost,map_smul,smul_eq_mul]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hq) _) hn
  refine ⟨hh,fun he => ?_⟩
  rw [he,map_zero] at hh
  exact lt_irrefl _ hh

/-- The pullback constraint is preserved under arbitrary scalar
changes of speed, including the marker multiplier and time reversal. -/
theorem annihilate (hx : x ∈ S) (c : ℝ) :
    omega₁ (state F (read X) (read Y) x) (c • eval H x) = 0 ∧
    omega₂ (state F (read X) (read Y) x) (c • eval H x) = 0 := by
  have ht := Cross.tangent (h.value x hx)
  simp only [map_smul,ht.1,ht.2.1,smul_zero,and_self]

end Cleared
end Stability.Period.Routing.Chart
