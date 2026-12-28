import Stability.AppendixD.Arithmetic.Interface

/-! Fourier sums with a fixed finite list of integer polynomial phases. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real

def Term.product (p q : Term) : Term where
  re := p.re * q.re - p.im * q.im
  im := p.re * q.im + p.im * q.re
  inputPower := p.inputPower + q.inputPower
  power := p.power + q.power
  phase := p.phase + q.phase
  zero := by simp [p.zero,q.zero]

theorem Term.product_eval (p q : Term) (e : ℕ) {T : ℝ} (ht : 0 < T) :
    (p.product q).eval e T = p.eval e T * q.eval e T := by
  have h : (T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold product eval
  dsimp
  rw [pow_add,zpow_add₀ h,Polynomial.eval₂_add,mul_add,Complex.ofReal_add,
      add_mul _ _ Complex.I,Complex.exp_add]
  push_cast
  have hr : ((p.re : ℂ) * q.re - p.im * q.im +
      (p.re * q.im + (p.im : ℂ) * q.re) * Complex.I) =
      (p.re + (p.im : ℂ) * Complex.I) * (q.re + (q.im : ℂ) * Complex.I) := by
    linear_combination -(p.im : ℂ) * q.im * Complex.I_sq
  rw [hr]
  ring

namespace Spectral
variable {f g : ℕ → ℝ → ℝ}

theorem congr (hf : Spectral f) (h : ∀ e T, f e T = g e T) : Spectral g :=
  (show f = g from funext fun e => funext (h e)) ▸ hf

theorem monomial (r : ℚ) (b : ℕ) (a : ℤ) :
    Spectral (fun e T => (r:ℝ) * e^b * T^a) := by
  refine ⟨[⟨r,0,b,a,0,by simp⟩],fun e T _ => ?_⟩
  simp [Term.eval]

theorem rat (r : ℚ) : Spectral (fun _ _ => (r:ℝ)) := by simpa using monomial r 0 0
theorem int (z : ℤ) : Spectral (fun _ _ => (z:ℝ)) := by simpa using rat z
theorem nat (n : ℕ) : Spectral (fun _ _ => (n:ℝ)) := by simpa using rat n
theorem one : Spectral (fun _ _ => 1) := by simpa using rat 1
theorem zero : Spectral (fun _ _ => 0) := by simpa using rat 0
theorem param : Spectral (fun e _ => (e:ℝ)) := by simpa using monomial 1 1 0
theorem time : Spectral (fun _ T => T) := by simpa using monomial 1 0 1
theorem invTime : Spectral (fun _ T => T⁻¹) := by simpa using monomial 1 0 (-1)

theorem add (hf : Spectral f) (hg : Spectral g) :
    Spectral (fun e T => f e T + g e T) := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨l++m,fun e T ht => by simp [hl e T ht,hm e T ht]⟩

theorem mul (hf : Spectral f) (hg : Spectral g) :
    Spectral (fun e T => f e T * g e T) := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨l.flatMap fun p => m.map (p.product ·),fun e T ht => ?_⟩
  rw [Complex.ofReal_mul,hl e T ht,hm e T ht]
  clear hl hm
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.flatMap_cons,List.sum_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,Term.product_eval _ _ _ ht, List.sum_map_mul_left,add_mul,ih]

theorem neg (hf : Spectral f) : Spectral (fun e T => -f e T) := by
  simpa using (rat (-1)).mul hf

theorem sub (hf : Spectral f) (hg : Spectral g) :
    Spectral (fun e T => f e T - g e T) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Spectral f) (n : ℕ) : Spectral (fun e T => f e T ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} [Fintype ι] {f : ℕ → ℝ → ι → ℝ}
    (h : ∀ i, Spectral (fun e T => f e T i)) :
    Spectral (fun e T => ∑ i, f e T i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

private def oscillation (r i : ℚ) (n : ℤ) (a : ℕ) (ha : 0 < a) : Term :=
  ⟨r,i,0,0,Polynomial.C n * Polynomial.X^a,by simp [zero_pow ha.ne']⟩

private theorem oscillation_eval (r i : ℚ) (n : ℤ) (a : ℕ) (ha : 0 < a) (e : ℕ) (T : ℝ) :
    (oscillation r i n a ha).eval e T =
      ((r:ℂ) + (i:ℂ) * Complex.I) * Complex.exp (↑(2 * π * ((n:ℝ)*T^a)) * Complex.I) := by
  simp only [oscillation,Term.eval,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
  simp

theorem sinPower (n : ℕ) {a : ℕ} (ha : 0 < a) :
    Spectral (fun _ T => sin (2 * π * ((n:ℝ) * T^a))) := by
  refine ⟨[oscillation 0 (-1/2) n a ha,oscillation 0 (1/2) (-n) a ha],fun e T _ => ?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,oscillation_eval]
  simp only [Int.cast_neg,neg_mul,mul_neg,Complex.ofReal_neg,Int.cast_natCast]
  rw [← Complex.cos_add_sin_I,← neg_mul,← Complex.cos_sub_sin_I,Complex.ofReal_sin]
  push_cast
  linear_combination Complex.sin (2 * (π:ℂ) * ((n:ℂ) * (T:ℂ)^a)) * Complex.I_sq

theorem cosPower (n : ℕ) {a : ℕ} (ha : 0 < a) :
    Spectral (fun _ T => cos (2 * π * ((n:ℝ) * T^a))) := by
  refine ⟨[oscillation (1/2) 0 n a ha,oscillation (1/2) 0 (-n) a ha],fun e T _ => ?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,oscillation_eval]
  simp only [Int.cast_neg,neg_mul,mul_neg,Complex.ofReal_neg,Int.cast_natCast]
  rw [← Complex.cos_add_sin_I,← neg_mul,← Complex.cos_sub_sin_I,Complex.ofReal_cos]
  push_cast
  ring

theorem sine {a : ℕ} (ha : 0 < a) : Spectral (fun _ T => sin (2 * π * T^a)) := by
  simpa using sinPower 1 ha

theorem cosine {a : ℕ} (ha : 0 < a) : Spectral (fun _ T => cos (2 * π * T^a)) := by
  simpa using cosPower 1 ha

end Spectral
end Stability.Isolation.Arithmetic
