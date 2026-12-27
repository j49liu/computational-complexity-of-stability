import Stability.Section08.TensorExchange

/-! # Directional derivatives of the quadratic constraints and their penalty -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

theorem dot_smul (x z : V ι) (a : ℝ) : dot x (a • z) = a * dot x z := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_swap (x z : V ι) : dot x z = dot z x := by
  simp only [dot,mul_comm]

theorem dot_scale (x z : V ι) (a : ℝ) : dot (a • x) z = a * dot x z := by
  rw [dot_swap,dot_smul,dot_swap]

theorem dot_sub (x y z : V ι) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem path_sq {f : ℝ → V ι} {v : V ι} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => sq (f s)) (2 * dot (f t) v) t := by
  simp only [sq,dot,Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun i s => f s i ^ 2)
  intro i _
  simpa [mul_assoc] using (hasDerivAt_pi.mp h i).fun_pow 2

theorem line_deriv (x v : V ι) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const v)

theorem sq_deriv (x v : V ι) : fderiv ℝ sq x v = 2 * dot x v := by
  have h := line_deriv x v
  have hs : DifferentiableAt ℝ sq (x + (0:ℝ) • v) := sq_cont.differentiable (by simp) _
  simpa using (hs.hasFDerivAt.comp_hasDerivAt (l := sq) (f := fun t : ℝ => x + t • v) 0 h).unique (path_sq h)

theorem rel_cont : ContDiff ℝ ∞ (rel (n := n) (k := k)) := by
  apply contDiff_pi.mpr
  rintro (_|⟨w,j,i⟩) <;> simp only [rel,core,block,sq] <;> fun_prop

theorem penalty_cont : ContDiff ℝ ∞ (penalty (n := n) (k := k)) :=
  sq_cont.comp rel_cont

theorem penalty_diff : Differentiable ℝ (penalty (n := n) (k := k)) :=
  penalty_cont.differentiable (by simp)

def dr (y h : State n k) : V (Constraint n k)
  | none => 2 * dot (core y) (core h) - 2 * dot (block y) (block h)
  | some (w,j,i) => (core h i * block y w + core y i * block h w) -
      (core h (w j) * block y (Function.update w j i) +
        core y (w j) * block h (Function.update w j i))

theorem path_rel {f : ℝ → State n k} {v : State n k} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => rel (f s)) (dr (f t) v) t := by
  have hc : HasDerivAt (fun s => core (f s)) (core v) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp h (Sum.inl i)
  have hb : HasDerivAt (fun s => block (f s)) (block v) t :=
    hasDerivAt_pi.mpr fun w => hasDerivAt_pi.mp h (Sum.inr w)
  apply hasDerivAt_pi.mpr
  rintro (_|⟨w,j,i⟩)
  · exact (path_sq hc).fun_sub (path_sq hb)
  · exact ((hasDerivAt_pi.mp hc i).fun_mul (hasDerivAt_pi.mp hb w)).fun_sub
      ((hasDerivAt_pi.mp hc (w j)).fun_mul (hasDerivAt_pi.mp hb (Function.update w j i)))

theorem penalty_deriv (y h : State n k) :
    fderiv ℝ penalty y h = 2 * dot (rel y) (dr y h) := by
  have hv := line_deriv y h
  have hd := penalty_diff (y + (0:ℝ) • h)
  simpa using (hd.hasFDerivAt.comp_hasDerivAt (l := penalty) (f := fun t : ℝ => y + t • h) 0 hv).unique (path_sq (path_rel hv))

theorem dr_self (y : State n k) : dr y y = (2:ℝ) • rel y := by
  funext a
  rcases a with _ | ⟨w,j,i⟩ <;>
    simp only [dr,rel,dot_self,Pi.smul_apply,smul_eq_mul] <;> ring

theorem euler (y : State n k) : fderiv ℝ penalty y y = 4 * penalty y := by
  rw [penalty_deriv,dr_self,dot_smul,dot_self,penalty]
  ring

theorem sq_difference (x v : V ι) : sq (x - v) = sq x - 2 * dot x v + sq v := by
  simp only [sq,dot,Pi.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rel_difference (y h : State n k) : rel (y-h) = rel y - dr y h + rel h := by
  have hc : core (y-h) = core y - core h := rfl
  have hb : block (y-h) = block y - block h := rfl
  funext a
  rcases a with _ | ⟨w,j,i⟩ <;>
    simp only [Pi.add_apply,Pi.sub_apply,rel,dr,hc,hb,sq_difference] <;> ring

theorem rel_scale (a : ℝ) (y : State n k) : rel (a • y) = a^2 • rel y := by
  have hc : core (a • y) = a • core y := rfl
  have hb : block (a • y) = a • block y := rfl
  funext i
  rcases i with _ | ⟨w,j,i⟩ <;>
    simp only [rel,hc,hb,sq_scale,Pi.smul_apply,smul_eq_mul] <;> ring

theorem penalty_scale (a : ℝ) (y : State n k) : penalty (a • y) = a^4 * penalty y := by
  rw [penalty,rel_scale,sq_scale,penalty]
  ring

theorem dr_scale (a : ℝ) (y h : State n k) : dr (a • y) h = a • dr y h := by
  have hc : core (a • y) = a • core y := rfl
  have hb : block (a • y) = a • block y := rfl
  funext i
  rcases i with _ | ⟨w,j,i⟩ <;>
    simp only [dr,hc,hb,dot_scale,Pi.smul_apply,smul_eq_mul] <;> ring

end Stability.Uniform.Tensor
