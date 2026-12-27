import Stability.Section08.TensorSphere

/-! # A quadratic skew matrix and a quadratic nonnegative reward -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace Sphere.Lift
variable {S : Sphere n J} (B : S.Lift k)

def matrix (e : ℕ) (y : State n k) : Matrix n :=
  (2:ℝ) • rotate (B.tangent.value e (block y)) (B.identity.value e (block y))

def D (e : ℕ) (y : State n k) := action (B.matrix e y) y
def P (e : ℕ) (y : State n k) := 2 * sq (B.reward.value e (block y))

theorem skew (e : ℕ) (y : State n k) (i j : Fin n) :
    B.matrix e y i j = - B.matrix e y j i := by
  simp only [matrix,Pi.smul_apply,smul_eq_mul]
  rw [rotate_skew _ _ i j,mul_neg]

theorem orthogonal (e : ℕ) (y : State n k) : dot y (B.D e y) = 0 :=
  action_tangent (B.skew e y) y

theorem nonneg (e : ℕ) (y : State n k) : 0 ≤ B.P e y :=
  mul_nonneg (by norm_num) (sq_nonneg' _)

theorem quadratic (e : ℕ) (a : ℝ) (y : State n k) : B.P e (a • y) = a^2 * B.P e y := by
  have hb : block (a • y) = a • block y := rfl
  rw [P,hb,B.reward.scale,sq_scale,P]
  ring

theorem matrix_scale (e : ℕ) (a : ℝ) (y : State n k) :
    B.matrix e (a • y) = a^2 • B.matrix e y := by
  have hb : block (a • y) = a • block y := rfl
  rw [matrix,hb,B.tangent.scale,B.identity.scale,matrix]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,rotate]
  ring

theorem cubic (e : ℕ) : Homogeneous 3 (B.D e) := by
  intro a y
  have hb : block (a • y) = a • block y := rfl
  have hc : core (a • y) = a • core y := rfl
  funext r
  rcases r with i|w <;> simp only [D,action,B.matrix_scale,Pi.smul_apply,smul_eq_mul,
    Sum.elim_inl,Sum.elim_inr,applyM,hb,hc,Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lifted_matrix (e : ℕ) {σ : ℝ} {x : V (Fin n)} (hs : σ^2 = 1) (hx : sq x = 1) :
    B.matrix e (lift k σ x) = rotate (S.T e x) x := by
  rw [matrix,B.tangent.lifted e σ hx,B.identity.lifted e σ hx]
  funext i j
  simp only [rotate,Pi.smul_apply,smul_eq_mul]
  have ha : 2 * (σ * half)^2 = 1 := by rw [mul_pow,hs,half_sq]; norm_num
  linear_combination (S.T e x i * x j - x i * S.T e x j) * ha

theorem lifted_P (e : ℕ) {σ : ℝ} {x : V (Fin n)} (hs : σ^2 = 1) (hx : sq x = 1) :
    B.P e (lift k σ x) = S.R x := by
  rw [P,B.reward.lifted e σ hx,sq_scale,S.squares,mul_pow,hs,half_sq]
  ring

theorem trajectory {e : ℕ} {σ : ℝ} {x : ℝ → V (Fin n)} (hs : σ^2 = 1)
    (h : Travels (S.T e) x) (t : ℝ) :
    lift k σ (x t) ∈ sheet n k ∧
    HasDerivAt (fun s => lift k σ (x s)) (B.D e (lift k σ (x t))) t := by
  have hx := (h t).1
  refine ⟨⟨σ,x t,hs,hx,rfl⟩,?_⟩
  rw [D,B.lifted_matrix e hs hx]
  apply action_path
  rw [rotate_apply _ _ (S.tangent e _ hx) hx]
  exact (h t).2

theorem invariant (e : ℕ) (p : State n k) (hp : p ∈ sheet n k) : dr p (B.D e p) = 0 := by
  obtain ⟨σ,x,hs,hx,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := S.through e x hx
  have h := path_rel (B.trajectory hs hq 0).2
  have he : (fun s => rel (lift k σ (q s))) = fun _ : ℝ => 0 :=
    funext fun t => lift_rel hs (hq t).1
  rw [he] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

end Sphere.Lift

end Stability.Uniform.Tensor

