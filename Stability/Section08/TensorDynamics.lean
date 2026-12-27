import Stability.Section08.TensorNormalForms
import Stability.Section08.TubeSource

/-! # Cubic dynamics with a quartic loss -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

structure Dynamics (n k : ℕ) where
  D : ℕ → State n k → State n k
  P : ℕ → State n k → ℝ
  cubic : ∀ e, Homogeneous 3 (D e)
  quadratic : ∀ e (a : ℝ) y, P e (a • y) = a^2 * P e y
  polyD : ∀ i, RatForm (fun e y => D e y i)
  polyP : RatForm P
  tangent : ∀ e y, dot y (D e y) = 0
  invariant : ∀ e p, p ∈ sheet n k → dr p (D e p) = 0
  nonneg : ∀ e y, 0 ≤ P e y
  finite : ∀ e, Plane.Index.FiniteSection e → ∃ M : ℝ, 0 ≤ M ∧
    ∀ p ∈ sheet n k, ∀ a b : ℝ, a ≤ b → ∃ v : ℝ → State n k, v b = p ∧
      (∀ t, v t ∈ sheet n k ∧ HasDerivAt v (D e (v t)) t) ∧
      (∫ s in a..b, P e (v s)) ≤ M
  infinite : ∀ e, ¬ Plane.Index.FiniteSection e → ∀ L : ℝ, ∃ v : ℝ → State n k,
    (∀ t, v t ∈ sheet n k ∧ HasDerivAt v (D e (v t)) t) ∧
      ∃ T, 0 ≤ T ∧ L < ∫ s in (0:ℝ)..T, P e (v s)

def loss (d : ℝ) (y : State n k) := 4 * d * penalty y

theorem loss_scale (d a : ℝ) (y : State n k) : loss d (a • y) = a^4 * loss d y := by
  rw [loss,penalty_scale,loss]
  ring

theorem loss_pos {d : ℝ} (hd : 0 ≤ d) (y : State n k) : 0 ≤ loss d y :=
  mul_nonneg (by positivity) (penalty_nonneg y)

theorem loss_form {d : ℕ → ℝ} (hd : RatForm (ι := Axis n k) (fun e _ => d e)) :
    RatForm (fun e (y : State n k) => loss (d e) y) :=
  (RatForm.four.mul hd).mul RatForm.cost

namespace Dynamics
variable (G : Dynamics n k)

def field (e : ℕ) (d : ℝ) (y : State n k) := G.D e y + G.P e y • y - d • grad y

theorem field_form {d : ℕ → ℝ} (hd : RatForm (ι := Axis n k) (fun e _ => d e))
    (i : Axis n k) : RatForm (fun e y => G.field e (d e) y i) :=
  ((G.polyD i).add (G.polyP.mul (RatForm.coord i))).sub (hd.mul (RatForm.gradient i))

theorem field_scale (e : ℕ) (d : ℝ) : Homogeneous 3 (G.field e d) := by
  intro a y
  rw [field,G.cubic e,G.quadratic,grad_scale,field,smul_sub,smul_add,smul_smul,
    smul_smul,smul_smul,smul_smul]
  rw [show a^2 * G.P e y * a = a^3 * G.P e y by ring,mul_comm d]

theorem radial (e : ℕ) (d : ℝ) (y : State n k) :
    radialRate sq (G.field e d) y = G.P e y * sq y - loss d y := by
  have ha (x v z : State n k) : dot x (v+z) = dot x v + dot x z := by
    simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [radialRate,sq_deriv,field,dot_sub,ha,G.tangent,dot_smul,dot_smul,dot_self,
    dot_swap y (grad y),grad_dot,euler,loss]
  ring

def energy (e : ℕ) (d : ℝ) : Balance.Energy (G.field e d) (loss d) where
  Q := sq
  smooth := sq_cont.differentiable (by simp)
  lower := norm_le_sq
  zero := by simp [sq]
  loss := by
    intro y
    have hr := G.radial e d y
    rw [radialRate] at hr
    linarith [mul_nonneg (G.nonneg e y) (sq_nonneg' y)]

theorem angular (e : ℕ) (d : ℝ) {y : State n k} (hy : sq y = 1) :
    angularField sq (G.field e d) y = G.D e y - d • normal y := by
  rw [angularField,G.radial,hy,mul_one,field,normal,loss,sub_smul,smul_sub,
    smul_smul,show 4*d*penalty y = d*(4*penalty y) by ring]
  abel

theorem reward (e : ℕ) (d : ℝ) {y : State n k} (hy : sq y = 1) :
    Balance.reward sq (G.field e d) (loss d) y = max 0 (2 * G.P e y - loss d y) := by
  rw [Balance.reward,G.radial,hy,mul_one]
  congr 1
  ring

theorem restricted (e : ℕ) (d : ℝ) {y : State n k} (hy : y ∈ sheet n k) :
    radialRate sq (G.field e d) y = G.P e y ∧
    angularField sq (G.field e d) y = G.D e y ∧
    Balance.reward sq (G.field e d) (loss d) y = 2 * G.P e y := by
  obtain ⟨h,_,hw,hg⟩ := on_sheet hy
  rw [G.radial,G.angular e d h,G.reward e d h]
  simp [loss,normal,hw,hg,h,mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (G.nonneg e y)]

theorem unbounded (d : ℝ) {e : ℕ} (he : ¬ Plane.Index.FiniteSection e) :
    Balance.Unbounded sq (G.field e d) := by
  intro L
  obtain ⟨v,hv,T,hT,hL⟩ := G.infinite e he L
  refine ⟨v,⟨fun t => (on_sheet (hv t).1).1,fun t => ?_⟩,T,hT,?_⟩
  · rw [(G.restricted e d (hv t).1).2.1]
    exact (hv t).2
  simp_rw [fun s => (G.restricted e d (hv s).1).1]
  exact hL

end Dynamics

end Stability.Uniform.Tensor

