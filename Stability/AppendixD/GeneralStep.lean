import Stability.AppendixD.HomogeneousStep

/-! # General radial gain on a complete turn

Freezing the starting radius in the oscillating term and in the
quadratic damping costs two separate errors. Here R bounds the
variation of squared radius and A bounds its value.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Set intervalIntegral Passage
variable {a b B ρ h τ A R L s : ℝ} {θ p x : ℝ → ℝ} {W : Wave B}

def cost (B ρ A R L : ℝ) := ρ + R*B + A*(2*B*(8*(B+ρ))) + L*(2*A*R)

theorem error_bound {x y k l d : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hr : |y-x| ≤ R)
    (hk : |k| ≤ B) (hl : |k-l| ≤ 2*B*(8*(B+ρ))) (hd : |d| ≤ ρ) (hL : 0 ≤ L) :
    |y*k-L*(y^2+s)+d - (x*l-L*(x^2+s))| ≤ cost B ρ A R L := by
  have hb := (abs_nonneg _).trans hk
  have hρ := (abs_nonneg _).trans hd
  have hA := (abs_nonneg _).trans hx
  have hR := (abs_nonneg _).trans hr
  rw [show y*k-L*(y^2+s)+d - (x*l-L*(x^2+s)) =
    d + (y-x)*k + x*(k-l) + (-L)*((y+x)*(y-x)) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    refine add_le_add ((abs_add_le ..).trans (add_le_add hd ?_)) ?_
    · rw [abs_mul]
      exact mul_le_mul hr hk (abs_nonneg _) hR
    rw [abs_mul]
    exact mul_le_mul hx hl (abs_nonneg _) hA
  rw [abs_mul,abs_neg,abs_of_nonneg hL,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith [abs_add_le y x]) hr (abs_nonneg _) (by positivity)) hL

structure Radial (θ p x : ℝ → ℝ) (a b ρ τ A R L s : ℝ) (K : Wave B) : Prop where
  pos : 0 < τ
  damp : 0 ≤ L
  active : 0 < x a
  cont : ContinuousOn (log ∘ x) (Icc a b)
  range : ∀ t ∈ Icc a b, |x t| ≤ A
  move : ∀ t ∈ Icc a b, |x t-x a| ≤ R
  deriv : ∀ t ∈ Ioo a b, ∃ q d : ℝ, HasDerivAt θ q t ∧ 0 ≤ q ∧ |d| ≤ ρ ∧
    HasDerivAt (log ∘ x) (τ*(x t*K.value (θ t) (p t) - L*((x t)^2+s)+d)*q) t

theorem Radial.freeze {K : Wave B} (r : Radial θ p x a b ρ τ A R L s K)
    (z : Phase θ p a b ρ W) :
    |log (x b) - log (x a) - τ*(x a*K.mean θ a b (p a) -
      L*((x a)^2+s)*(θ b-θ a))| ≤ 8*(τ*cost B ρ A R L) := by
  let g := fun t => τ*(x a*K.value t (p a) - L*((x a)^2+s))
  have hc : Continuous g :=
    continuous_const.mul ((continuous_const.mul (K.cont _)).sub continuous_const)
  have he : (∫ t in θ a..θ b, g t) =
      τ*(x a*K.mean θ a b (p a) - L*((x a)^2+s)*(θ b-θ a)) := by
    unfold g Wave.mean
    rw [intervalIntegral.integral_const_mul,integral_sub
      ((K.cont _).intervalIntegrable _ _ |>.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [← he]
  have h₀ := r.range a (left_mem_Icc.mpr z.arc.order)
  have hA := (abs_nonneg _).trans h₀
  have hR := (abs_nonneg _).trans (r.move a (left_mem_Icc.mpr z.arc.order))
  have ht := r.pos
  have hL := r.damp
  have hρ := z.error
  have hB := W.nonneg
  apply z.arc.freeze (y := log ∘ x) hc r.cont (by unfold cost; positivity)
  intro t hh
  obtain ⟨q,d,hq,hq',hd,hv⟩ := r.deriv t hh
  refine ⟨q,_,hq,hv,?_⟩
  have h' := Ioo_subset_Icc_self hh
  have hl := (K.lip (θ t) (p a) (p t)).trans
    (mul_le_mul_of_nonneg_left (z.move h') (by positivity))
  have hw := error_bound (s := s) h₀ (r.range t h') (r.move t h') (K.size (θ t) (p t)) hl hd hL
  unfold g
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg ht.le,abs_of_nonneg hq']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw ht.le) hq'

theorem Radial.turn {K : Wave B} {C G V : ℝ} (r : Radial θ p x a b ρ τ A R L s K)
    (z : Phase θ p a b ρ W) (hs : 0 < s) (hc : 1 ≤ C) (he : L*(θ b-θ a) = h*C)
    (hp : Step h (p a) (p b)) (hv : |V| ≤ 2) (hn : Near (p a) → 1/2 ≤ V)
    (hm : A * |K.mean θ a b (p a)-h*G*V| + 8*cost B ρ A R L ≤ h*s) :
    Turn h τ C s G (p a) (p b) (x a) (x b) := by
  let err := (log (x b)-log (x a))/(h*τ) - (x a*G*V - C*((x a)^2+s))
  have ht := r.pos
  have hh := hp.positive
  have ha := r.range a (left_mem_Icc.mpr z.arc.order)
  have hl := r.freeze z
  have hx := mul_le_mul_of_nonneg_right ha (abs_nonneg (K.mean θ a b (p a)-h*G*V))
  rw [← abs_mul] at hx
  have he' : log (x b) - log (x a) = h*τ*(x a*G*V-C*(x a^2+s)+err) := by
    unfold err
    field_simp
    ring
  refine ⟨hp,ht,hc,hs,r.active,V,err,hv,hn,?_,he'⟩
  rw [show L*(x a^2+s)*(θ b-θ a) = h*C*(x a^2+s) by rw [← he]; ring] at hl
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ht.le
  have h₃ := mul_le_mul_of_nonneg_left hm ht.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (mul_pos hh ht) <;>
    linarith only [he',h₁,h₂,h₃,(abs_le.mp hl).1,(abs_le.mp hl).2]

end Stability.Isolation.ClockTime
