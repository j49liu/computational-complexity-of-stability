import Stability.Section08.Frame
import Stability.Section08.Extend

/-! # Rational coordinate polynomials with a natural number parameter -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

def Form (f : ℕ → Direction k → ℝ) : Prop :=
  ∃ p : MvPolynomial (Option (Fin (3*k+3+2))) ℚ, ∀ e x, eval e (frame k x) p = f e x

def CForm (f : ℕ → Direction k → ℂ) : Prop :=
  Form (fun e x => (f e x).re) ∧ Form (fun e x => (f e x).im)

namespace Form
variable {f g : ℕ → Direction k → ℝ}

theorem coord (i : Coordinate k) : Form (fun _ x => read x i) := by
  exact ⟨MvPolynomial.X (some (index k i)),fun e x => by simp [eval, frame_apply]⟩

theorem parameter : Form (k := k) (fun e _ => e) :=
  ⟨MvPolynomial.X none, fun e x => by simp [eval]⟩

theorem rat (c : ℚ) : Form (k := k) (fun _ _ => c) :=
  ⟨MvPolynomial.C c,fun e x => by simp [eval]⟩

theorem integer (c : ℤ) : Form (k := k) (fun _ _ => c) := by
  simpa using rat (k := k) (c : ℚ)

theorem zero : Form (k := k) (fun _ _ => 0) := by simpa using rat (k := k) 0

theorem one : Form (k := k) (fun _ _ => 1) := by simpa using rat (k := k) 1

theorem sixteen : Form (k := k) (fun _ _ => 16) := by simpa using rat (k := k) 16

theorem half : Form (k := k) (fun _ _ => 1/2) := by simpa using rat (k := k) (1/2)

theorem add (hf : Form f) (hg : Form g) : Form (fun e x => f e x + g e x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p + q,fun e x => by rw [map_add,hp,hq]⟩

theorem sub (hf : Form f) (hg : Form g) : Form (fun e x => f e x - g e x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p - q,fun e x => by rw [map_sub,hp,hq]⟩

theorem mul (hf : Form f) (hg : Form g) : Form (fun e x => f e x * g e x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p * q,fun e x => by rw [map_mul,hp,hq]⟩

theorem neg (hf : Form f) : Form (fun e x => -f e x) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨-p,fun e x => by rw [map_neg,hp]⟩

theorem pow (hf : Form f) (n : ℕ) : Form (fun e x => f e x ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n,fun e x => by rw [map_pow,hp]⟩

theorem sum {ι : Type} {s : Finset ι} {F : ι → ℕ → Direction k → ℝ}
    (h : ∀ i, Form (F i)) : Form (fun e x => ∑ i ∈ s, F i e x) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i,fun e x => by simp only [map_sum,hp]⟩

theorem prod {ι : Type} {s : Finset ι} {F : ι → ℕ → Direction k → ℝ}
    (h : ∀ i, Form (F i)) : Form (fun e x => ∏ i ∈ s, F i e x) := by
  choose p hp using h
  exact ⟨∏ i ∈ s, p i,fun e x => by simp only [map_prod,hp]⟩

end Form


namespace CForm
variable {f g : ℕ → Direction k → ℂ}

theorem z : CForm (k := k) (fun _ x => x.1.1) := ⟨Form.coord .zre,Form.coord .zim⟩
theorem y (i : Fin k) : CForm (fun _ x => x.1.2.1 i) :=
  ⟨Form.coord (.yre i),Form.coord (.yim i)⟩

theorem mul (hf : CForm f) (hg : CForm g) : CForm (fun e x => f e x * g e x) :=
  ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem sq (hf : CForm f) : CForm (fun e x => f e x ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

theorem conj (hf : CForm f) : CForm (fun e x => star (f e x)) :=
  ⟨hf.1,hf.2.neg⟩

theorem norm (hf : CForm f) : Form (fun e x => ‖f e x‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (hf.1.mul hf.1).add (hf.2.mul hf.2)

theorem denom (hf : CForm f) : CForm (fun e x => 1 - f e x ^ 2 / 2) := by
  simp only [CForm,Complex.sub_re,Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.one_re,Complex.one_im]
  simpa only [div_eq_mul_inv,one_mul] using
    And.intro (Form.one.sub (hf.sq.1.mul Form.half)) (Form.zero.sub (hf.sq.2.mul Form.half))

theorem spin_form (hf : CForm f) : CForm (fun e x => spin (f e x)) := by
  have hI : CForm (k := k) (fun _ _ => Complex.I) := ⟨Form.zero,Form.one⟩
  have hr : CForm (fun e x => ((‖f e x‖^2 : ℝ) : ℂ)) := ⟨hf.norm,Form.zero⟩
  exact (hI.mul hr).mul hf

end CForm
end Direction
end Stability.Uniform
