import Stability.AppendixC.SlitAlgebra

/-! # Complex arithmetic on scalar Taylor names

A complex multiplier is a pair of real multipliers. In the cleared
field every occurrence of the input series is linear over the reals.
Only the multiplier and its coordinate functions need to be independent
of the program index. -/

noncomputable section
namespace Stability.Slit
open Plane Pad Power
open scoped ComplexConjugate

variable {n : ℕ}

namespace TimesC
variable {f g : Space n → ℂ} {u : Space n → ℝ} {h : ℕ → Space n → ℂ}

theorem ofReal (hu : Times u) : TimesC (fun x => (u x : ℂ)) :=
  ⟨hu,Times.zero⟩

theorem one : TimesC (fun _ : Space n => (1:ℂ)) :=
  ⟨Times.one,Times.zero⟩

theorem imag : TimesC (fun _ : Space n => Complex.I) :=
  ⟨Times.zero,Times.one⟩

theorem add (hf : TimesC f) (hg : TimesC g) : TimesC (fun x => f x + g x) :=
  ⟨Times.add hf.1 hg.1,Times.add hf.2 hg.2⟩

theorem sub (hf : TimesC f) (hg : TimesC g) : TimesC (fun x => f x - g x) :=
  ⟨Times.sub hf.1 hg.1,Times.sub hf.2 hg.2⟩

theorem mul (hf : TimesC f) (hg : TimesC g) : TimesC (fun x => f x * g x) :=
  ⟨Times.sub (Times.mul hf.1 hg.1) (Times.mul hf.2 hg.2),
    Times.add (Times.mul hf.1 hg.2) (Times.mul hf.2 hg.1)⟩

theorem pow (hf : TimesC f) (m : ℕ) : TimesC (fun x => f x ^ m) := by
  induction m with
  | zero => simpa using (one (n := n))
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem half (hf : TimesC f) : TimesC (fun x => f x / 2) := by
  have hh := hf.mul (ofReal (Times.rat (n := n) (1/2)))
  simpa [div_eq_mul_inv] using hh

theorem conjugate (hf : TimesC f) : TimesC (fun x => conj (f x)) :=
  ⟨hf.1,Times.neg hf.2⟩

theorem norm_sq (hf : TimesC f) : Times (fun x => ‖f x‖ ^ 2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact Times.add (Times.mul hf.1 hf.1) (Times.mul hf.2 hf.2)

theorem name (hf : TimesC f) : NamedC (fun _ x => f x) := ⟨Times.name hf.1,Times.name hf.2⟩

theorem times (hf : TimesC f) (hh : NamedC h) : NamedC (fun e x => f x * h e x) :=
  ⟨(Times.times hf.1 hh.1).sub (Times.times hf.2 hh.2),(Times.times hf.1 hh.2).add (Times.times hf.2 hh.1)⟩

theorem times_right (hf : TimesC f) (hh : NamedC h) : NamedC (fun e x => h e x * f x) := by
  simpa only [mul_comm] using hf.times hh

theorem inner (hf : TimesC f) (hh : NamedC h) :
    Named (fun e x => inner ℝ (f x) (h e x)) := by
  simp only [Complex.inner]
  exact (hf.conjugate.times_right hh).1

end TimesC

namespace NamedC
variable {f g : ℕ → Space n → ℂ}

theorem add (hf : NamedC f) (hg : NamedC g) : NamedC (fun e x => f e x + g e x) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem sub (hf : NamedC f) (hg : NamedC g) : NamedC (fun e x => f e x - g e x) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem smul {u : Space n → ℝ} (hu : Times u) (hf : NamedC f) :
    NamedC (fun e x => u x • f e x) := by
  simp only [Complex.real_smul]
  exact (TimesC.ofReal hu).times hf

theorem smul_right {u : ℕ → Space n → ℝ} {g : Space n → ℂ}
    (hu : Named u) (hg : TimesC g) : NamedC (fun e x => u e x • g x) := by
  simp only [Complex.real_smul]
  exact hg.times_right ⟨hu,Times.name Times.zero⟩

end NamedC
end Stability.Slit

