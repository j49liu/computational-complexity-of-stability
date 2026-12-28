import Stability.AppendixD.Compiler.Sphere
import Stability.Section08.HomogeneousDegree

/-! # Homogeneous layers of the four-coordinate fields -/
noncomputable section
namespace Stability.Isolation.Compiler
open Filter Stability.Isolation.Geometry

abbrev VectorFamily := ℕ → State → State

def layer (ℓ : ℕ) (f g h : ScalarFamily) : VectorFamily := fun e x =>
  rotate (X x ^ ℓ * f e x / 2) (X x ^ ℓ * g e x / 2) (X x ^ ℓ * h e x / 2) x

/-- The even part in the second plane carries one additional real coordinate. -/
def correction (ℓ : ℕ) (h : ScalarFamily) : VectorFamily := fun e x =>
  rotate 0 0 (X x ^ ℓ * h e x * x.1 0 / 2) x

variable {f g h : ScalarFamily}

theorem layer_lists (hf : Sphere f) (hg : Sphere g) (hh : Sphere h) :
    ∀ᶠ ℓ : ℕ in atTop, Lists (layer ℓ f g h) := by
  filter_upwards [hf.clear,hg.clear,hh.clear] with ℓ a b c
  exact Printable.rotation a.half b.half c.half

theorem correction_lists (hh : Sphere h) :
    ∀ᶠ ℓ : ℕ in atTop, Lists (correction ℓ h) := by
  filter_upwards [hh.clear] with ℓ a
  exact Printable.rotation Printable.zero Printable.zero (a.mul Printable.z₁).half

theorem rotate_scale (k : ℕ) (r A B C : ℝ) (x : State) :
    rotate (r^k*A) (r^k*B) (r^k*C) (r • x) = r^(k+1) • rotate A B C x := by
  apply Pulses.Word.Coding.coords_injective
  simp [Pulses.Word.Coding.coords,rotate,rotor,pow_succ]
  exact ⟨⟨by ring,by ring⟩,by ring,by ring⟩

theorem rotate_factor (r A B C : ℝ) (x : State) :
    rotate (r*A) (r*B) (r*C) x = r • rotate A B C x := by
  apply Pulses.Word.Coding.coords_injective
  simp [Pulses.Word.Coding.coords,rotate,rotor]
  exact ⟨⟨by ring,by ring⟩,by ring,by ring⟩

theorem rotate_add (A B C D E F : ℝ) (x : State) :
    rotate A B C x + rotate D E F x = rotate (A+D) (B+E) (C+F) x := by
  apply Pulses.Word.Coding.coords_injective
  simp [Pulses.Word.Coding.coords,rotate,rotor]
  exact ⟨⟨by ring,by ring⟩,by ring,by ring⟩

theorem layer_homogeneous (hf : Sphere f) (hg : Sphere g) (hh : Sphere h) (ℓ e : ℕ) :
    Homogeneous (2*ℓ+1) (layer ℓ f g h e) := by
  intro r x
  by_cases hr : r = 0
  · simp [hr,layer]
  by_cases hx : x = 0
  · simp [hx,layer]
  unfold layer
  rw [hf.scale hr _ hx,hg.scale hr _ hx,hh.scale hr _ hx,X_smul,mul_pow,← rotate_scale,pow_mul]
  congr 1 <;> ring

theorem correction_homogeneous (hh : Sphere h) (ℓ e : ℕ) :
    Homogeneous (2*ℓ+1+1) (correction ℓ h e) := by
  intro r x
  by_cases hr : r = 0
  · simp [hr,correction]
  by_cases hx : x = 0
  · simp [hx,correction]
  unfold correction
  rw [hh.scale hr _ hx,X_smul,mul_pow,← rotate_scale,pow_succ r (2*ℓ),pow_mul,
    Prod.smul_fst,Pi.smul_apply,smul_eq_mul,mul_zero]
  congr 1
  ring

theorem nonzero_layer {e ℓ : ℕ} {x : State} (hx : x ≠ 0) (hf : f e x ≠ 0) :
    layer ℓ f g h e x ≠ 0 :=
  rotate_ne_zero hx (.inl (div_ne_zero
    (mul_ne_zero (pow_ne_zero ℓ (X_pos hx).ne') hf) two_ne_zero))

theorem nonzero_correction {e ℓ : ℕ} {x : State} (hx : x ≠ 0) (hw : 0 < W x)
    (hz : x.1 0 ≠ 0) (hh : h e x ≠ 0) : correction ℓ h e x ≠ 0 :=
  rotate_ne_zero hx (.inr (.inr ⟨div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero ℓ (X_pos hx).ne') hh) hz) two_ne_zero,hw⟩))

end Stability.Isolation.Compiler
