import Stability.AppendixB.Reduction
import Stability.Section02.Polynomial

/-! # Real Taylor blocks of the oscillator forcing

For the complex forcing in the second rotation we expand each power
of x + i y separately. The sum of absolute values in degree n+1 at
a common radius R is exactly the old scalar majorant at 2R. -/
noncomputable section
namespace Stability.Resonance.Expansion
open Plane Pad Power Finset Complex
open Plane.Escape (coords)

/-- Only the first two real variables occur in the forcing. -/
def supported (k : Multi 2) : Prop := k.2 = 0 ∧ 0 < k.1.1 + k.1.2

instance (k : Multi 2) : Decidable (supported k) := by unfold supported; infer_instance

def factor (e : ℕ) (k : Multi 2) : ℂ :=
  let m := k.1.1 + k.1.2
  if supported k then
    coefficients (active e) (m-1) * (m.choose k.1.1:ℂ) * I^k.1.2
  else 0

def atom (e : ℕ) (x y : ℂ) (k : Multi 2) := factor e k * x^k.1.1 * y^k.1.2

def term (e : ℕ) (x y : ℂ) (n j : ℕ) :=
  coefficients (active e) n * ((n+1).choose j:ℂ) * I^(n+1-j) * x^j * y^(n+1-j)

theorem sum_degree (e : ℕ) (x y : ℂ) (n : ℕ) :
    ∑ j ∈ range (n+1+1), term e x y n j =
      coefficients (active e) n * (x + y*I)^(n+1) := by
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [term,mul_pow]
  ring

theorem abs_degree (e : ℕ) (x y : ℂ) (n : ℕ) :
    ∑ j ∈ range (n+1+1), ‖term e x y n j‖ =
      ‖coefficients (active e) n‖ * (‖x‖ + ‖y‖)^(n+1) := by
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [term,norm_mul,norm_pow,norm_natCast,norm_I,one_pow,mul_one]
  ring

abbrev Slots (N : ℕ) := Σ n : ℕ, Fin (n+N+1+1)

def slot (N : ℕ) (p : Slots N) : Multi 2 :=
  ((p.2.val,p.1+N+1-p.2.val),0)

theorem slot_inj (N : ℕ) : Function.Injective (slot N) := by
  rintro ⟨m,i⟩ ⟨n,j⟩ h
  simp only [slot,Prod.mk.injEq] at h
  have he : m = n := by omega
  subst n
  rw [show i = j from Fin.ext (by omega)]

theorem slot_degree (N : ℕ) (p : Slots N) : degree (slot N p) = p.1+N+1 := by
  simp only [slot,degree,Pi.zero_apply,sum_const_zero,add_zero]
  omega

theorem atom_slot (e : ℕ) (x y : ℂ) (N : ℕ) (p : Slots N) :
    atom e x y (slot N p) = term e x y (p.1+N) p.2.val := by
  have hm : p.2.val + (p.1+N+1-p.2.val) = p.1+N+1 := by omega
  simp [atom,slot,factor,supported,hm,term]

theorem outside (e : ℕ) (x y : ℂ) (N : ℕ) (k : Multi 2)
    (hd : N < degree k) (hn : k ∉ Set.range (slot N)) : atom e x y k = 0 := by
  have h : ¬ supported k := by
    rintro ⟨h,_⟩
    simp [degree,h] at hd
    refine hn ⟨⟨k.1.1+k.1.2-N-1,⟨k.1.1,by omega⟩⟩,?_⟩
    apply Prod.ext
    · apply Prod.ext <;> simp only [slot]; omega
    exact h.symm
  simp [atom,factor,h]

def mass (e : ℕ) (x y : ℂ) (n : ℕ) :=
  ‖coefficients (active e) n‖ * (‖x‖+‖y‖)^(n+1)

theorem mass_sum (e : ℕ) (x y : ℂ) : Summable (mass e x y) := by
  have he : ‖((‖x‖+‖y‖:ℝ):ℂ)‖ = ‖x‖+‖y‖ := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  unfold mass
  simpa only [norm_mul,norm_pow,he] using
    majorant (active e) ((‖x‖+‖y‖:ℝ):ℂ)

/-- The nonnegative sum over all slots past the cutoff. -/
theorem slots_sum (e : ℕ) (x y : ℂ) (N : ℕ) :
    HasSum (fun p : Slots N => ‖atom e x y (slot N p)‖)
      (∑' n, mass e x y (n+N)) := by
  have hi : Summable (fun n => mass e x y (n+N)) :=
    (summable_nat_add_iff N).mpr (mass_sum e x y)
  have hd (n : ℕ) : HasSum (fun i : Fin (n+N+1+1) =>
      ‖atom e x y (slot N ⟨n,i⟩)‖) (mass e x y (n+N)) := by
    simp only [atom_slot,mass,← abs_degree]
    rw [← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  apply hi.hasSum.sigma_of_hasSum hd
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fun n => (hd n).summable,hi.congr fun n => (hd n).tsum_eq.symm⟩

theorem hasSum_atom (e : ℕ) (x y : ℂ) :
    HasSum (atom e x y) (∑' n, coefficients (active e) n * (x+y*I)^(n+1)) := by
  apply ((slot_inj 0).hasSum_iff ?_).mp
  · refine (majorant (active e) (x+y*I)).of_norm.hasSum.sigma_of_hasSum ?_
      (slots_sum e x y 0).summable.of_norm
    intro n
    rw [← sum_degree,← Fin.sum_univ_eq_sum_range]
    simp only [Function.comp_apply,atom_slot,Nat.add_zero]
    exact hasSum_fintype _
  · intro k hn
    by_cases hd : 0 < degree k
    · exact outside e x y 0 k hd hn
    have h : ¬ supported k := by
      rintro ⟨_,hpos⟩
      unfold degree at hd
      omega
    simp [atom,factor,h]


/-- Embed a complex increment in the last two components. -/
def output : ℂ →L[ℝ] Space 2 :=
  (0 : ℂ →L[ℝ] Euler.Net.Pt).prod coords.toContinuousLinearMap

theorem output_apply (z : ℂ) : output z = (0,coords z) := rfl

theorem output_le (z : ℂ) : ‖output z‖ ≤ ‖z‖ := by
  rw [output_apply,Prod.norm_def,norm_zero]
  exact max_le (norm_nonneg _) (Euler.Net.norm_coords _)

theorem monomial_output (e : ℕ) (p : Space 2) (k : Multi 2) :
    output (atom e (p.1 0) (p.1 1) k) =
      monomial p k • output (factor e k) := by
  rw [← map_smul]
  by_cases h : supported k
  · congr 1
    rw [atom,monomial,h.1,Complex.real_smul]
    simp only [Pi.zero_apply,pow_zero,prod_const_one,mul_one,ofReal_mul,ofReal_pow]
    ring
  · simp [atom,factor,h]

theorem represents (e : ℕ) (p : Space 2) :
    HasSum (fun k => monomial p k • output (factor e k))
      (output (∑' n, coefficients (active e) n * (coords.symm p.1)^(n+1))) := by
  have h : (↑(p.1 0) : ℂ) + ↑(p.1 1)*I = coords.symm p.1 :=
    Complex.re_add_im (coords.symm p.1)
  have hs := hasSum_atom e (p.1 0) (p.1 1)
  rw [h] at hs
  exact (hs.mapL output).congr_fun (fun k => (monomial_output e p k).symm)

theorem atom_bound (e R : ℕ) (k : Multi 2) :
    (R:ℝ)^degree k * ‖output (factor e k)‖ ≤ ‖atom e R R k‖ := by
  by_cases h : supported k
  · refine (mul_le_mul_of_nonneg_left (output_le _) (by positivity :
      0 ≤ (R:ℝ)^degree k)).trans_eq ?_
    simp only [atom,norm_mul,norm_pow,norm_natCast,degree,h.1,Pi.zero_apply,
      sum_const_zero,add_zero,pow_add]
    ring
  · simp [atom,factor,h]

/-- The tail bound accounts for all four-variable multi-indices, including
indices with positive powers of one of the two response coordinates. -/
theorem tail (e R d : ℕ) :
    AbsoluteTail (fun k => output (factor e k)) R d (4*R+d+1) := by
  intro s hs
  let N := 4*R+d
  let f := fun k : Multi 2 => if N < degree k then ‖atom e R R k‖ else 0
  have ht : HasSum f (∑' n, mass e R R (n+N)) := by
    apply ((slot_inj N).hasSum_iff (f := f) ?_).mp
    · have he : f ∘ slot N = fun p => ‖atom e R R (slot N p)‖ := by
        funext p
        simp only [Function.comp_apply,f,slot_degree]
        rw [ite_eq_left (by omega)]
      rw [he]
      exact slots_sum e R R N
    · intro k hk
      unfold f
      split
      · rename_i h
        rw [outside _ _ _ _ _ h hk,norm_zero]
      · rfl
  have hb : (∑' n, mass e R R (n+N)) ≤ (1:ℝ)/2^d := by
    simpa only [mass,N,norm_natCast,← two_mul,div_pow,one_pow] using effective_tail e R d
  refine (sum_le_sum (g := f) ?_).trans
    ((ht.summable.sum_le_tsum s (fun k _ => by unfold f; split <;> positivity)).trans
      (ht.tsum_eq.trans_le hb))
  intro k hk
  unfold f
  rw [ite_eq_left (show N < degree k from hs k hk)]
  exact atom_bound e R k

end Stability.Resonance.Expansion
