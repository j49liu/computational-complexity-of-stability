import Stability.Section08.IsolatedSpin

/-! # Complete trajectories of the rotating sphere

In the rotating frame the second vector is constant. The first has
length u and follows a trajectory of the old sphere with clock speed
μ (μu)^(2k), where μ = a²+b². The integral identity includes speed zero.
-/

noncomputable section
namespace Stability.Uniform.Tensor.Spin
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {n k : ℕ} {J : Type} [Fintype J]

def pack (a b : ℝ) (x y : V (Fin n)) := put a b (a • x - b • y) (b • x + a • y)

theorem read_pack (a b : ℝ) (x y : V (Fin n)) :
    Z (pack a b x y) = (a^2 + b^2) • x := by
  simp only [pack,Z,putA,putB,putX,putY]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem rigid (a b : ℝ) (x y : V (Fin n)) :
    sq (a • x - b • y) + sq (b • x + a • y) = (a^2 + b^2) * (sq x + sq y) := by
  simp only [sq,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pack_sq (a b : ℝ) (x y : V (Fin n)) :
    sq (pack a b x y) = a^2 + b^2 + (a^2+b^2) * (sq x + sq y) := by
  rw [pack,put_sq,rigid]

theorem unpack {a b : ℝ} (h : 0 < a^2 + b^2) (x y : V (Fin n)) :
    ∃ u w, put a b x y = pack a b u w := by
  refine ⟨(a^2+b^2)⁻¹ • (a • x + b • y), (a^2+b^2)⁻¹ • (a • y - b • x), ?_⟩
  unfold pack
  congr 1 <;> funext i <;>
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp <;> ring

def first (a b T t : ℝ) := cos (t-T) * a - sin (t-T) * b
def second (a b T t : ℝ) := sin (t-T) * a + cos (t-T) * b

theorem turns (a b T t : ℝ) :
    (first a b T t)^2 + (second a b T t)^2 = a^2+b^2 := by
  unfold first second
  linear_combination (a^2+b^2)*Real.sin_sq_add_cos_sq (t-T)

theorem first_deriv (a b T t : ℝ) :
    HasDerivAt (first a b T) (-second a b T t) t := by
  have h := (((Real.hasDerivAt_cos (t-T)).comp_sub_const t T).mul_const a).sub
    (((Real.hasDerivAt_sin (t-T)).comp_sub_const t T).mul_const b)
  exact h.congr_deriv (by unfold second; ring)

theorem second_deriv (a b T t : ℝ) :
    HasDerivAt (second a b T) (first a b T t) t := by
  have h := (((Real.hasDerivAt_sin (t-T)).comp_sub_const t T).mul_const a).add
    (((Real.hasDerivAt_cos (t-T)).comp_sub_const t T).mul_const b)
  exact h.congr_deriv (by unfold first; ring)

def freq (k : ℕ) (a b u : ℝ) := (a^2+b^2) * ((a^2+b^2)*u)^(2*k)

theorem freq_nonneg (k : ℕ) (a b u : ℝ) : 0 ≤ freq k a b u := by
  rw [freq,pow_mul]
  positivity

def ride (k : ℕ) (a b T u : ℝ) (w : V (Fin n)) (q : ℝ → V (Fin n)) (t : ℝ) :=
  pack (first a b T t) (second a b T t) (u • q (freq k a b u * t)) w

theorem ride_end (a b T u : ℝ) (w : V (Fin n)) (q : ℝ → V (Fin n)) :
    ride k a b T u w q T = pack a b (u • q (freq k a b u * T)) w := by
  simp [ride,first,second]

namespace Data
variable {S : Sphere n J} (D : Data S k)
variable {e : ℕ} {q : ℝ → V (Fin n)}

theorem carries (a b T u : ℝ) (w : V (Fin n)) (hq : Travels (S.T e) q) (t : ℝ) :
    HasDerivAt (ride k a b T u w q) (D.T e (ride k a b T u w q t)) t := by
  let c := freq k a b u
  let v := fun t => u • q (c*t)
  have hv : HasDerivAt v (D.vel e (Z (ride k a b T u w q t))) t := by
    have hq' : HasDerivAt (fun s => q (c*s)) (c • S.T e (q (c*t))) t := by
      have ht : HasDerivAt (fun s => c*s) c t := by
        simpa using (hasDerivAt_id' t).const_mul c
      exact (hq _).2.scomp t ht
    apply (hq'.const_smul u).congr_deriv
    rw [ride,read_pack,turns,smul_smul,smul_smul,D.flow_scale _ _ (hq _).1]
    change (u*c) • S.T e (q (c*t)) = _ • S.T e (q (c*t))
    congr 1
    unfold c freq
    rw [pow_succ]
    ring
  have hl := first_deriv a b T t
  have hr := second_deriv a b T t
  apply (put_deriv hl hr ((hl.fun_smul hv).sub (hr.smul_const w))
    ((hr.fun_smul hv).add (hl.smul_const w))).congr_deriv
  simp only [Data.T,ride,pack,putA,putB,putX,putY,v,c,neg_smul]
  congr 1 <;> abel

theorem travels (a b T u : ℝ) (w : V (Fin n)) (hq : Travels (S.T e) q)
    (h1 : a^2+b^2 + (a^2+b^2) * (u^2 + sq w) = 1) :
    Travels (D.T e) (ride k a b T u w q) := by
  intro t
  refine ⟨?_,D.carries _ _ _ _ _ hq t⟩
  rw [ride,pack_sq,turns,sq_scale,(hq _).1,mul_one,h1]

theorem instantaneous (a b T u : ℝ) (w : V (Fin n)) (hq : Travels (S.T e) q) (t : ℝ) :
    D.R (ride k a b T u w q t) = freq k a b u * S.R (q (freq k a b u * t)) := by
  rw [D.reward,ride,read_pack,turns,smul_smul,D.factors_scale _ (hq _).1,
    sq_scale,S.squares]
  simp only [pack,putA,putB,turns,freq]
  rw [mul_comm 2 k,pow_mul]
  ring

theorem integrated (a b T u : ℝ) (w : V (Fin n)) (hq : Travels (S.T e) q) (l r : ℝ) :
    (∫ t in l..r, D.R (ride k a b T u w q t)) =
      ∫ t in (freq k a b u*l)..(freq k a b u*r), S.R (q t) := by
  simp_rw [D.instantaneous _ _ _ _ _ hq]
  rw [intervalIntegral.integral_const_mul]
  exact intervalIntegral.smul_integral_comp_mul_left (fun s => S.R (q s)) _

end Data
end Stability.Uniform.Tensor.Spin
