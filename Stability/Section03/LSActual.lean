import Stability.Section03.LSGenerators
import Stability.Section03.LSUniform
import Stability.Section03.LSVariation
import Stability.Section03.LSComparison

/-! The scaled word and the angular equation driven by all its pulses. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Rows Set

def Controlled (w : List Letter) (K H : ℕ) (p : Input) :=
  ∀ l ∈ w, ‖Force l (p,small p H)‖ ≤ p.T^K ∧
    |(Force l (p,small p H)).1| ≤ (p.T^2)⁻¹

theorem scaled_word {m : ℕ} (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D J : ℕ) :
    ∃ (w : List Letter) (b M K H₀ : ℕ), 0 < b ∧ 0 < M ∧
      ∀ H : ℕ, H₀ ≤ H → ∀ p : Input, H₀+2 ≤ p.T →
      p.e ≤ p.T → |p.x.1| ≤ p.T →
      Controlled w K H p ∧ Runs w p.e p.t (small p H) p.x (result w p (small p H)) ∧
      ‖result w p (small p H) - p.x -
        (p.T^(H*b))⁻¹ • ((c^M * test P a D p.e p.t p.x.1 p.x.2,0) : State)‖ ≤
        (p.T^(H*b+J))⁻¹ := by
  obtain ⟨w,b,M,hb,hM,h⟩ := synthesis P a D
  obtain ⟨L,hL⟩ := choose_parameter
    (U := fun e t x => (c^M * test P a D e t x.1 x.2,0)) h J
  obtain ⟨K,N,hN⟩ := list_bound w
  refine ⟨w,b,M,K,L+N+1,hb,hM,fun H hH p ht he hx =>
    ⟨?_,hL H (by omega) p (by push_cast at ht; linarith) he hx⟩⟩
  have hp := p.pos
  have h₁ : 1 < p.T := by push_cast at ht; linarith
  have hε : 0 < small p H := by unfold small; positivity
  apply hN (p,small p H)
  refine ⟨?_,he,hx,?_⟩
  · push_cast at ht; dsimp; linarith
  · dsimp only
    rw [abs_of_pos hε]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_right₀ h₁ (by omega : N < H))

def pulse (w : List Letter) (α : Fin w.length → ℝ) (H N : ℕ)
    (p : Input) (θ : ℝ) (i : Fin w.length) :=
  kernel p.T N (α i) θ • Force (w.get i) (p,small p H)

def driven (w : List Letter) (α : Fin w.length → ℝ) (H N : ℕ)
    (p : Input) (θ q : ℝ) :=
  (q, (0:ℝ)) + ∑ i, pulse w α H N p θ i

variable {w : List Letter} {α : Fin w.length → ℝ} {K H N : ℕ}
  {p : Input} {θ q : ℝ}

theorem radial_bound (hc : Controlled w K H p) (hq : |q| ≤ (p.T^2)⁻¹) :
    |(driven w α H N p θ q).1| ≤ 1 / p.T^2 * envelope p.T N α θ := by
  rw [driven,Prod.fst_add,Prod.fst_sum,envelope,mul_add,mul_one,one_div,Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add hq
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  simp only [pulse,Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos (kernel_pos p.pos)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _ (w.get_mem i)).2 (kernel_pos p.pos).le

theorem omitted (hc : Controlled w K H p) (i : Fin w.length) {A : ℝ}
    (hA : 0 ≤ A) (ht : ∀ j, j ≠ i → kernel p.T N (α j) θ ≤ A / p.T^N) :
    ‖driven w α H N p θ q - pulse w α H N p θ i‖ ≤
      |q| + w.length * (A / p.T^N * p.T^K) := by
  let S := Finset.univ.erase i
  have hS : S.card ≤ w.length := by
    simpa using (Finset.card_le_univ S)
  have hp := p.pos
  have h := Finset.sum_erase_eq_sub (s := Finset.univ)
    (f := pulse w α H N p θ) (Finset.mem_univ i)
  rw [driven,add_sub_assoc,← h]
  refine (norm_add_le _ _).trans (add_le_add (by simp [Prod.norm_def])
    ((norm_sum_le _ _).trans ?_))
  calc
    _ ≤ ∑ _j ∈ S, A / p.T^N * p.T^K := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [pulse,norm_smul,Real.norm_eq_abs,abs_of_pos (kernel_pos hp)]
      exact mul_le_mul (ht _ (Finset.mem_erase.mp hj).1)
        (hc _ (w.get_mem j)).1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

theorem partial_turn {e : ℕ} {t : Time} {a b R : ℝ} {x v : ℝ → State} {d : ℝ → ℝ}
    (hab : a ≤ b) (hshort : b ≤ a + 2*π)
    (hv : ContinuousOn v (Icc a b)) (hx : ∀ s ∈ Icc a b, HasDerivAt x (v s) s)
    (h : ∀ s ∈ Icc a b, v s = driven w α H N ⟨e,t,x s⟩ s (d s))
    (hc : ∀ y : State, |y.1| ≤ R + 1 → Controlled w K H ⟨e,t,y⟩)
    (hd : ∀ s ∈ Icc a b, |(x s).1| ≤ R + 1 → |d s| ≤ ((t:ℝ)^2)⁻¹)
    (hi : |(x a).1| ≤ R)
    (hs : 1 / (t:ℝ)^2 * ((1 + w.length) * (2*π)) < 1) :
    |(x b).1 - (x a).1| ≤ 1 / (t:ℝ)^2 * ((1 + w.length) * (2*π)) := by
  have hv' : ∀ s ∈ Icc a b, HasDerivAt (fun u => (x u).1) (v s).1 s :=
    fun s hs' => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hx s hs')
  have h' := variation_on_strip (R := R) t.property zero_le_one N α hab hshort
    hv.fst hv' (fun s hs' hr => by
      rw [h s hs']
      exact radial_bound (hc (x s) hr) (hd s hs' hr)) hi (by simpa using hs)
  simpa using h'

end Stability.Pulses.Word
