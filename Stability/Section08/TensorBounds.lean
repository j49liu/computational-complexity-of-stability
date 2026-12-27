import Stability.Section08.TensorForms

/-! # Polynomial bounds for size and variation on the unit ball

The bounds are rational polynomials in the index. This allows the
coefficient of the gradient to be printed by the same algorithm. -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

def Bound (f : V ι → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ (∀ x, ‖x‖ ≤ 1 → |f x| ≤ b) ∧
    ∀ x z, ‖x‖ ≤ 1 → ‖z‖ ≤ 1 → |f x - f z| ≤ b * ‖x-z‖

namespace Bound
variable {f g : V ι → ℝ} {a b : ℝ}

theorem mono (h : Bound f a) (hab : a ≤ b) : Bound f b :=
  ⟨h.1.trans hab, fun x hx => (h.2.1 x hx).trans hab,
    fun x z hx hz => (h.2.2 x z hx hz).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

theorem const (a b : ℝ) (h : |a| ≤ b) : Bound (ι := ι) (fun _ => a) b := by
  have hb := (abs_nonneg _).trans h
  exact ⟨hb,fun _ _ => h,fun _ _ _ _ => by simp [mul_nonneg hb (norm_nonneg _)]⟩

theorem coord (i : ι) : Bound (fun x => x i) 1 := by
  refine ⟨zero_le_one,fun x hx => (norm_le_pi_norm x i).trans hx,fun x z _ _ => ?_⟩
  rw [one_mul]
  exact norm_le_pi_norm (x-z) i

theorem add (h : Bound f a) (k : Bound g b) : Bound (fun x => f x + g x) (a+b) := by
  refine ⟨add_nonneg h.1 k.1,fun x hx => (abs_add_le _ _).trans
    (add_le_add (h.2.1 x hx) (k.2.1 x hx)),fun x z hx hz => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.2.2 x z hx hz) (k.2.2 x z hx hz))

theorem mul (h : Bound f a) (k : Bound g b) : Bound (fun x => f x * g x) (2*a*b) := by
  have ha := h.1
  have hb := k.1
  refine ⟨by positivity,fun x hx => ?_,fun x z hx hz => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (h.2.1 x hx) (k.2.1 x hx) (abs_nonneg _) ha).trans
      (by nlinarith [mul_nonneg ha hb])
  rw [show f x * g x - f z * g z = (f x - f z) * g x + f z * (g x - g z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hu := mul_le_mul (h.2.2 x z hx hz) (k.2.1 x hx) (abs_nonneg _) (by positivity)
  have hv := mul_le_mul (h.2.1 z hz) (k.2.2 x z hx hz) (abs_nonneg _) ha
  exact (add_le_add hu hv).trans_eq (by ring)
end Bound

theorem RatForm.bound {f : ℕ → V ι → ℝ} (h : RatForm f) :
    ∃ b : ℕ → ℝ, RatForm (ι := ι) (fun e _ => b e) ∧ ∀ e, Bound (f e) (b e) := by
  obtain ⟨p,hp⟩ := h
  rw [← show (fun e x => run e x p) = f from funext fun e => funext (hp e)]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨m,hm⟩ := exists_nat_gt |(a:ℝ)|
    refine ⟨fun _ => m,RatForm.nat m,fun e => ?_⟩
    simp [run]
    exact Bound.const _ _ hm.le
  | add p q h g =>
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨b,hb,g⟩ := g
    refine ⟨fun e => a e + b e,ha.add hb,fun e => ?_⟩
    simp only [map_add]
    exact (h e).add (g e)
  | mul_X p i h =>
    obtain ⟨a,ha,h⟩ := h
    simp only [map_mul]
    cases i with
    | none =>
      refine ⟨fun e => 2*a e*e,(RatForm.two.mul ha).mul RatForm.param,fun e => ?_⟩
      simp only [run,MvPolynomial.aeval_X,Option.elim]
      exact (h e).mul (Bound.const (e:ℝ) _ (by simp))
    | some i =>
      refine ⟨fun e => 2*a e*1,(RatForm.two.mul ha).mul RatForm.one,fun e => ?_⟩
      simp only [run,MvPolynomial.aeval_X,Option.elim]
      exact (h e).mul (Bound.coord i)

theorem family_bound {f : ℕ → V ι → V J}
    (h : ∀ j, RatForm (fun e x => f e x j)) :
    ∃ b : ℕ → ℝ, RatForm (ι := ι) (fun e _ => b e) ∧
      ∀ e, 0 ≤ b e ∧ ∀ x z, ‖x‖ ≤ 1 → ‖z‖ ≤ 1 →
        ‖f e x - f e z‖ ≤ b e * ‖x-z‖ := by
  choose a ha h using fun j => (h j).bound
  have h₀ (j : J) (e : ℕ) := (h j e).1
  refine ⟨fun e => ∑ j, a j e,RatForm.sum ha,fun e => ?_⟩
  have hs : 0 ≤ ∑ j, a j e := Finset.sum_nonneg fun j _ => h₀ j e
  refine ⟨hs,fun x z hx hz => (pi_norm_le_iff_of_nonneg (mul_nonneg hs (norm_nonneg _))).mpr ?_⟩
  intro j
  have hle : a j e ≤ ∑ i, a i e := Finset.single_le_sum (f := fun i => a i e)
    (fun i _ => h₀ i e) (Finset.mem_univ j)
  exact ((h j e).mono hle).2.2 x z hx hz

end Stability.Uniform.Tensor
