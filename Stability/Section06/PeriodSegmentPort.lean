import Stability.Section06.PeriodTubePassage
import Stability.Section04.Stack

/-! # The working rectangles of Corollary 6.3

In transverse coordinates we impose the half-width tests at both
ends of the affine transfer. An explicit radius works simultaneously
at every port, including the narrow side of a pop. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle
open Stability.Period.Section (E)

variable {b : ℕ} {R η : ℝ} {e : Move b} {u v : Bool → Word b}

/-- The physical transverse axes are right then left. This order gives
positive determinant with the upward longitudinal axis. -/
def index (i : Bool) : Fin 2 := if i then 1 else 0

def pair (x : Bool → ℝ) : E := fun k => x (decide (k = 1))

@[simp] theorem pair_index (x : Bool → ℝ) (i : Bool) : pair x (index i) = x i := by
  cases i <;> rfl

theorem ext {x y : E} (h : ∀ i, x (index i) = y (index i)) : x = y := by
  funext i
  fin_cases i
  · exact h false
  · exact h true

def act (R : ℝ) : Move b → E → E
  | .idle => id
  | .cross i d a => fun x k =>
    if k = index i then pop R (digit d) (x k) else push R (digit a) (x k)

@[simp] theorem act_read (i : Bool) (d a : Letter b) (x : E) :
    act R (.cross i d a) x (index i) = pop R (digit d) (x (index i)) := by
  simp [act]

@[simp] theorem act_write (i : Bool) (d a : Letter b) (x : E) :
    act R (.cross i d a) x (index (!i)) = push R (digit a) (x (index (!i))) := by
  have h : index (!i) ≠ index i := by cases i <;> decide
  simp [act,h]

theorem act_continuous : Continuous (act R e) := by
  cases e with
  | idle => exact continuous_id
  | cross i d a =>
    apply continuous_pi
    intro k
    by_cases h : k = index i <;> simp only [act,h,ite_true,ite_false,pop,push] <;> fun_prop

theorem stretch (hR : 1 < R) (e : Move b) (x y : E) :
    dist (act R e x) (act R e y) ≤ R * dist x y := by
  have hr : 0 < R := by linarith
  have hi : dist x y ≤ R * dist x y := le_mul_of_one_le_left dist_nonneg hR.le
  cases e with
  | idle => exact hi
  | cross i d a =>
    apply (dist_pi_le_iff (by positivity)).mpr
    intro k
    have hk := dist_le_pi_dist x y k
    by_cases h : k = index i
    · simp only [act,h,ite_true,pop,Real.dist_eq,sub_sub_sub_cancel_right,← mul_sub,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y (index i)) hr.le
    · simp only [act,ite_eq_right h,push,Real.dist_eq,← sub_div,add_sub_add_right_eq_sub,
        abs_div,abs_of_pos hr]
      exact (div_le_self (abs_nonneg _) hR.le).trans (hk.trans hi)

def encode (R : ℝ) (u : Bool → Word b) : E := pair (value R ∘ u)

theorem step (hR : 1 < R) (hm : Matches e u v) :
    act R e (encode R u) = encode R v := by
  have h := (hm.port hR le_rfl).2.2
  cases e with
  | idle => exact congrArg pair (Eq.symm h)
  | cross i d a =>
    apply ext
    intro k
    rcases show k = i ∨ k = !i by cases i <;> cases k <;> decide with rfl | rfl
    · rw [act_read,encode,encode,pair_index,pair_index]
      exact h.1.symm
    · rw [act_write,encode,encode,pair_index,pair_index]
      exact h.2.symm

structure Width (b : ℕ) (R η : ℝ) : Prop where
  large : 1 < R
  positive : 0 < η
  thin : η < 1/2
  alphabet : ((b:ℝ)+1)/(R-1) ≤ η/10

/-- The active exit can be narrower than the rectangle on which
the inverse and its derivatives are estimated. -/
def radius (R η : ℝ) := η / (32*R)
def port (R η : ℝ) (e : Move b) := {x : E | ‖x‖ < η/2 ∧ ‖act R e x‖ < η/2}
def core (R η : ℝ) (e : Move b) :=
  closedBall (0:E) (3*η/20) ∩ act R e ⁻¹' closedBall (0:E) (3*η/20)

theorem compact_core : IsCompact (core R η e) :=
  (isCompact_closedBall _ _).inter_right (isClosed_closedBall.preimage act_continuous)

namespace Width

variable (h : Width b R η)
include h

theorem bound (u : Bool → Word b) : ‖encode R u‖ ≤ η/10 := by
  apply (pi_norm_le_iff_of_nonneg (by linarith [h.positive])).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact (value_bound h.large _).trans h.alphabet

theorem inside (e : Move b) : core R η e ⊆ port R η e := by
  rintro x ⟨hx,hy⟩
  have he : 3*η/20 < η/2 := by linarith [h.positive]
  exact ⟨(mem_closedBall_zero_iff.mp hx).trans_lt he,(mem_closedBall_zero_iff.mp hy).trans_lt he⟩

theorem margin (hm : Matches e u v) : closedBall (encode R u) (radius R η) ⊆ core R η e := by
  intro x hx
  have hr : 0 < R := by linarith [h.large]
  have hd : R * dist x (encode R u) ≤ η/32 := by
    have he := (le_div_iff₀ (show 0 < 32*R by positivity)).mp (mem_closedBall.mp hx)
    linarith
  have hd₁ := (le_mul_of_one_le_left dist_nonneg h.large.le).trans hd
  have hd₂ := (stretch h.large e x (encode R u)).trans hd
  rw [step h.large hm] at hd₂
  have small {w : Bool → Word b} {y : E} (hy : dist y (encode R w) ≤ η/32) :
      y ∈ closedBall (0:E) (3*η/20) := by
    rw [dist_eq_norm] at hy
    apply mem_closedBall_zero_iff.mpr
    linarith [norm_sub_norm_le y (encode R w), h.bound w, h.positive]
  exact ⟨small hd₁,small hd₂⟩

end Width

theorem open_port : IsOpen (port R η e) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt act_continuous.norm continuous_const)

theorem affine (e : Move b) (x y : E) {a c : ℝ} (h : a + c = 1) :
    act R e (a • x + c • y) = a • act R e x + c • act R e y := by
  cases e with
  | idle => rfl
  | cross i d j =>
    funext k
    by_cases hi : k = index i
    · simp only [act,hi,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pop]
      linear_combination (digit d : ℝ) * h
    · simp only [act,ite_eq_right hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,push,div_eq_mul_inv]
      linear_combination -(digit j : ℝ) * R⁻¹ * h

theorem convex_port : Convex ℝ (port R η e) := by
  intro x hx y hy a c ha hc h
  have combine {z w : E} (hz : ‖z‖ < η/2) (hw : ‖w‖ < η/2) :
      ‖a • z + c • w‖ < η/2 := mem_ball_zero_iff.mp
    (convex_ball (0:E) (η/2) (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hw) ha hc h)
  exact ⟨combine hx.1 hy.1,by rw [affine e x y h]; exact combine hx.2 hy.2⟩

def reverse : Move b → Move b
  | .idle => .idle
  | .cross i d a => .cross (!i) a d

theorem inverse (hR : 1 < R) (e : Move b) (x : E) :
    act R (reverse e) (act R e x) = x := by
  cases e with
  | idle => rfl
  | cross i d a =>
    have hr : R ≠ 0 := by linarith
    apply ext
    intro k
    rw [reverse]
    rcases show k = i ∨ k = !i by cases i <;> cases k <;> decide with rfl | rfl
    · have hw := act_write (R := R) (!k) a d (act R (.cross k d a) x)
      rw [Bool.not_not] at hw
      rw [hw,act_read,push,pop,sub_add_cancel]
      field_simp
    · rw [act_read,act_write,pop_push hr]

theorem arrival (hR : 1 < R) (e : Move b) :
    act R e '' port R η e = port R η (reverse e) := by
  have r : reverse (reverse e) = e := by cases e <;> simp [reverse]
  have inv (x : E) : act R e (act R (reverse e) x) = x := by
    simpa only [r] using inverse hR (reverse e) x
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.2,by rw [inverse hR]; exact hx.1⟩
  · intro x hx
    exact ⟨_,⟨hx.2,by rw [inv]; exact hx.1⟩,inv x⟩

/-- Distinct read digits separate the closed exit rectangles.
Reversing a transfer gives the entrance version with write digits. -/
theorem separate {i : Bool} {d d' : Letter b} (hη : η < 1/2) (hd : d ≠ d')
    (R : ℝ) (a a' : Letter b) :
    Disjoint (closure (port R η (.cross i d a))) (closure (port R η (.cross i d' a'))) := by
  have bound {j k : Letter b} {x : E} (hx : x ∈ closure (port R η (.cross i j k))) :
      |pop R (digit j) (x (index i))| ≤ η/2 := by
    have h : closure (port R η (.cross i j k)) ⊆
        {y | ‖act R (.cross i j k) y‖ ≤ η/2} :=
      closure_minimal (fun y hy => hy.2.le) (isClosed_le act_continuous.norm continuous_const)
    simpa only [act_read,Real.norm_eq_abs] using
      (norm_le_pi_norm _ (index i)).trans (show ‖act R (.cross i j k) x‖ ≤ η/2 from h hx)
  rw [Set.disjoint_left]
  intro x hx hy
  exact hd (Fin.ext (Nat.succ.inj (digit_unique (by linarith : η/2 < 1/2) (bound hx) (bound hy))))

end Stability.Period.Routing.Chart.Segment
