import Stability.AppendixD.Clock.Substitution

/-! # Partial fractions in homogeneous coordinates

For one new factor we split its numerator as a linear combination of
the two old and new denominators. Evaluation at a pole then identifies
the coefficient with its explicit product formula. This proof also
works at the point where the tangent half-angle is infinite. -/

noncomputable section
namespace Stability.Isolation.Clock
open Finset

variable {m : ℕ}

def product (a : Fin m → ℝ) (s : Finset (Fin m)) (x y : ℝ) :=
  ∏ i ∈ s, (x-a i*y)

theorem product_erase (a : Fin m → ℝ) (s : Finset (Fin m)) {i : Fin m} (hi : i ∈ s)
    (x y : ℝ) : (x-a i*y) * product a (s.erase i) x y = product a s x y :=
  mul_prod_erase _ (fun j => x-a j*y) hi

private theorem partial_exists (a b : Fin m → ℝ) (ha : Function.Injective a)
    (s : Finset (Fin m)) :
    ∃ c : Fin m → ℝ, ∀ x y : ℝ, product b s x y = product a s x y +
      ∑ i ∈ s, c i * y * product a (s.erase i) x y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [product]⟩
  | @insert k s hk ih =>
    obtain ⟨c,hc⟩ := ih
    let r (i : Fin m) := (a i - b k)/(a i - a k)
    let d (i : Fin m) := c i * (1-r i)
    let C := a k - b k + ∑ i ∈ s, d i
    refine ⟨fun i => if i = k then C else c i*r i,fun x y => ?_⟩
    have key (i : Fin m) (hi : i ∈ s) :
        (x-b k*y)*(c i*y*product a (s.erase i) x y) =
          (if i = k then C else c i*r i) * y * product a ((insert k s).erase i) x y +
          d i*y*product a s x y := by
      have hne : i ≠ k := ne_of_mem_of_not_mem hi hk
      have he : x-b k*y = r i*(x-a k*y)+(1-r i)*(x-a i*y) := by
        have hn : a i - a k ≠ 0 := sub_ne_zero.mpr (ha.ne hne)
        unfold r
        field_simp
        ring
      rw [ite_eq_right hne,erase_insert_of_ne hne.symm,← product_erase a s hi,he]
      have hki : k ∉ s.erase i := fun h => hk (mem_of_mem_erase h)
      unfold d product
      rw [prod_insert hki]
      ring
    have expand (w : Fin m → ℝ) :
        product w (insert k s) x y = (x-w k*y)*product w s x y := prod_insert hk
    rw [expand,expand,hc,mul_add,mul_sum,sum_insert hk,erase_insert hk]
    simp only [ite_true]
    rw [sum_congr rfl key,sum_add_distrib]
    unfold C
    rw [← sum_mul,← sum_mul]
    ring

def residue (a b : Fin m → ℝ) (i : Fin m) :=
  (a i - b i) * ∏ j ∈ univ.erase i, (a i - b j)/(a i - a j)

theorem partial_fraction (a b : Fin m → ℝ) (ha : Function.Injective a) (x y : ℝ) :
    product b univ x y = product a univ x y +
      ∑ i, residue a b i * y * product a (univ.erase i) x y := by
  obtain ⟨c,hc⟩ := partial_exists a b ha univ
  have he (i : Fin m) : c i = residue a b i := by
    have hi := hc (a i) 1
    have hz (s : Finset (Fin m)) (hs : i ∈ s) : product a s (a i) 1 = 0 :=
      prod_eq_zero hs (by simp)
    rw [hz _ (mem_univ _),zero_add,sum_eq_single_of_mem i (mem_univ _),mul_one] at hi
    · rw [← product_erase b _ (mem_univ i),mul_one] at hi
      unfold residue
      rw [prod_div_distrib,← mul_div_assoc,eq_div_iff]
      · simpa [product] using hi.symm
      apply prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1.symm)
    intro j _ hji
    rw [hz _ (mem_erase.mpr ⟨hji.symm,mem_univ _⟩),mul_zero]
  simpa only [he] using hc x y

theorem fraction_sum (a b : Fin m → ℝ) (ha : Function.Injective a) (x y : ℝ)
    (hn : ∀ i, x-a i*y ≠ 0) :
    product b univ x y / product a univ x y =
      1 + ∑ i, residue a b i * (y/(x-a i*y)) := by
  have hp : product a univ x y ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hn i)
  rw [div_eq_iff hp,partial_fraction a b ha,add_mul,one_mul,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← product_erase a _ (mem_univ i)]
  rw [← mul_assoc, mul_assoc (residue a b i) _ (x - a i*y), div_mul_cancel₀ _ (hn i)]

end Stability.Isolation.Clock
