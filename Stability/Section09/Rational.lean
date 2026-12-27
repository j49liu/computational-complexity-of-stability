import Stability.Section09.Cap

/-! # Rational polynomial expressions in arbitrary finite coordinates -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

inductive Form : (Vec ι → ℝ) → Prop
  | rat (c : ℚ) : Form (fun _ => c)
  | var (i : ι) : Form (fun x => x i)
  | add {f g} : Form f → Form g → Form (fun x => f x + g x)
  | mul {f g} : Form f → Form g → Form (fun x => f x * g x)

def VForm (f : Vec ι → Vec κ) := ∀ i, Form (fun x => f x i)

namespace Form
variable {f g : Vec ι → ℝ}

theorem change (hf : Form f) (h : ∀ x, f x = g x) : Form g := (funext h : f = g) ▸ hf

theorem zero : Form (ι := ι) (fun _ => 0) := by simpa using rat (ι := ι) 0
theorem one : Form (ι := ι) (fun _ => 1) := by simpa using rat (ι := ι) 1
theorem two : Form (ι := ι) (fun _ => 2) := by simpa using rat (ι := ι) 2
theorem half : Form (ι := ι) (fun _ => (2:ℝ)⁻¹) := by simpa using rat (ι := ι) (2⁻¹)
theorem neg (hf : Form f) : Form (fun x => -f x) := by simpa using (rat (-1)).mul hf
theorem sub (hf : Form f) (hg : Form g) : Form (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Form f) (d : ℕ) : Form (fun x => f x ^ d) := by
  induction d with
  | zero => simpa using (one (ι := ι))
  | succ d ih => simpa only [pow_succ] using ih.mul hf

theorem sum {u : κ → Vec ι → ℝ} (s : Finset κ) (h : ∀ i, Form (u i)) :
    Form (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (ι := ι))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem product {u : κ → Vec ι → ℝ} (s : Finset κ) (h : ∀ i, Form (u i)) :
    Form (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (ι := ι))
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem comp (hf : Form f) {y : Vec κ → Vec ι} (hy : VForm y) :
    Form (fun x => f (y x)) := by
  induction hf with
  | rat c => exact rat c
  | var i => exact hy i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem eval {x : Vec ι → Vec κ} (hx : VForm x) (p : MvPolynomial κ ℚ) :
    Form (fun v => MvPolynomial.aeval (x v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (rat (ι := ι) c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp => simpa only [map_mul,MvPolynomial.aeval_X] using hp.mul (hx j)

theorem contDiff [Fintype ι] (hf : Form f) : ContDiff ℝ 1 f := by
  induction hf with
  | rat c => exact contDiff_const
  | var i => fun_prop
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

end Form

namespace VForm
variable {f g : Vec ι → Vec κ} {w : Vec ι → ℝ}

theorem id : VForm (ι := ι) (fun x => x) := Form.var

theorem zero : VForm (ι := ι) (κ := κ) (fun _ => 0) := fun _ => Form.zero

theorem comp (hf : VForm f) {y : Vec μ → Vec ι} (hy : VForm y) :
    VForm (fun x => f (y x)) := fun i => (hf i).comp hy

theorem add (hf : VForm f) (hg : VForm g) : VForm (fun x => f x + g x) :=
  fun i => (hf i).add (hg i)

theorem sub (hf : VForm f) (hg : VForm g) : VForm (fun x => f x - g x) :=
  fun i => (hf i).sub (hg i)

theorem scale (hw : Form w) (hf : VForm f) : VForm (fun x => w x • f x) :=
  fun i => hw.mul (hf i)

theorem pair (hf : VForm f) {g : Vec ι → Vec μ} (hg : VForm g) :
    VForm (fun x => cat (f x) (g x)) := by
  rintro (j | j)
  · exact hf j
  · exact hg j

theorem left {f : Vec ι → Vec (κ ⊕ μ)} (hf : VForm f) : VForm (fun x => fst (f x)) :=
  fun i => hf (.inl i)
theorem right {f : Vec ι → Vec (κ ⊕ μ)} (hf : VForm f) : VForm (fun x => snd (f x)) :=
  fun i => hf (.inr i)
theorem attach (hw : Form w) (hf : VForm f) : VForm (fun x => cap (w x) (f x)) := by
  rintro (_ | i)
  · exact hw
  · exact hf i
theorem drop {f : Vec ι → Cap κ} (hf : VForm f) : VForm (fun x => body (f x)) :=
  fun i => hf (some i)

theorem dot [Fintype κ] (hf : VForm f) (hg : VForm g) :
    Form (fun x => prod (f x) (g x)) :=
  Form.sum (u := fun i x => f x i * g x i) Finset.univ (fun i => (hf i).mul (hg i))

theorem square [Fintype κ] (hf : VForm f) : Form (fun x => size (f x)) := hf.dot hf

theorem contDiff [Fintype ι] [Fintype κ] (hf : VForm f) : ContDiff ℝ 1 f :=
  contDiff_pi.mpr fun i => (hf i).contDiff

end VForm

end Stability.Reward

