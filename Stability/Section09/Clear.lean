import Stability.Section09.Rational
import Stability.Section09.CapProject

/-! # Uniform exponents for clearing denominators, including the zero set -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

def Clears (f : Vec ι → ℝ) (d : ℕ) :=
  ∀ {κ : Type} {r : Vec κ → ℝ} {y : Vec κ → Vec ι}, Form r →
    VForm (fun x => (r x)^2 • y x) → Form (fun x => r x^d * f (y x))

theorem Clears.raise {f : Vec ι → ℝ} {d n : ℕ} (h : Clears f d) (hn : d ≤ n) :
    Clears f n := by
  intro κ r y hr hy
  apply ((hr.pow (n-d)).mul (h hr hy)).change
  intro x
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hn]

theorem Form.clears {f : Vec ι → ℝ} (hf : Form f) : ∀ᶠ d in atTop, Clears f d := by
  induction hf with
  | rat c => exact Eventually.of_forall fun d {_ _ _} hr _ => (hr.pow d).mul (Form.rat c)
  | var i =>
    have hh : Clears (fun x : Vec ι => x i) 2 := fun {_ _ _} _ hy => hy i
    exact (eventually_ge_atTop _).mono fun _ he => hh.raise he
  | add _ _ h k =>
    filter_upwards [h,k] with d hd he
    intro κ r y hr hy
    simp only [mul_add]
    exact (hd hr hy).add (he hr hy)
  | @mul f g _ _ h k =>
    obtain ⟨d,hd⟩ := h.exists
    obtain ⟨n,hn⟩ := k.exists
    have hh : Clears (fun x => f x * g x) (d+n) := by
      intro κ r y hr hy
      apply ((hd hr hy).mul (hn hr hy)).change
      intro x
      rw [pow_add]
      ring
    exact (eventually_ge_atTop _).mono fun _ he => hh.raise he

def VClear (f : Vec ι → Vec κ) (d : ℕ) := ∀ i, Clears (fun x => f x i) d

theorem VForm.clear [Fintype κ] {f : Vec ι → Vec κ} (hf : VForm f) :
    ∀ᶠ d in atTop, VClear f d := eventually_all.mpr fun i => (hf i).clears

theorem VClear.raise {f : Vec ι → Vec κ} {d n : ℕ} (h : VClear f d) (hn : d ≤ n) :
    VClear f n := fun i => Clears.raise (f := fun x => f x i) (d := d) (h i) hn

theorem VClear.use {f : Vec ι → Vec κ} {d : ℕ} (h : VClear f d)
    {r : Vec μ → ℝ} {y : Vec μ → Vec ι} (hr : Form r)
    (hy : VForm (fun x => (r x)^2 • y x)) : VForm (fun x => r x^d • f (y x)) :=
  fun i => h i hr hy

theorem clear_ratio {r : Vec μ → ℝ} {y : Vec μ → Vec ι} (hr : Form r) (hy : VForm y) :
    VForm (fun x => r x ^ 2 • ((r x)⁻¹ • y x)) := by
  have he (x : Vec μ) : r x ^ 2 • ((r x)⁻¹ • y x) = r x • y x := by
    by_cases hz : r x = 0
    · simp [hz]
    rw [smul_smul,sq,mul_assoc,mul_inv_cancel₀ hz,mul_one]
  simp_rw [he]
  exact VForm.scale hr hy

theorem clear_cap {r w : Vec μ → ℝ} {y : Vec μ → Vec ι} (hr : Form r) (hw : Form w)
    (hy : VForm (fun x => r x ^ 2 • y x)) :
    VForm (fun x => r x ^ 2 • cap (w x) (y x)) := by
  rintro (_ | i)
  · exact (hr.pow 2).mul hw
  · exact hy i

end Stability.Reward
