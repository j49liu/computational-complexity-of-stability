import Stability.Section09.Rational
import Stability.Section09.Extended

/-! # Rationality of the enlarged equations and tests -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Complex
open scoped ComplexConjugate

def CForm (f : Vec ι → ℂ) := Form (fun x => (f x).re) ∧ Form (fun x => (f x).im)

namespace CForm
variable {f g : Vec ι → ℂ}

theorem ofReal {r : Vec ι → ℝ} (hr : Form r) : CForm (fun x => (r x:ℂ)) :=
  ⟨hr,Form.zero⟩

theorem pair {u v : Vec ι → ℝ} (hu : Form u) (hv : Form v) :
    CForm (fun x => Select.pair (u x) (v x)) := by
  simpa [CForm,Select.pair] using And.intro hu hv

theorem i : CForm (ι := ι) (fun _ => I) := ⟨Form.zero,Form.one⟩
theorem one : CForm (ι := ι) (fun _ => 1) := ⟨Form.one,Form.zero⟩

theorem mul (hf : CForm f) (hg : CForm g) : CForm (fun x => f x * g x) :=
  ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem sub (hf : CForm f) (hg : CForm g) : CForm (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem sq (hf : CForm f) : CForm (fun x => f x^2) := by
  simpa only [pow_two] using hf.mul hf

theorem conjugate (hf : CForm f) : CForm (fun x => conj (f x)) := ⟨hf.1,hf.2.neg⟩

theorem half (hf : CForm f) : CForm (fun x => f x / 2) := by
  simp only [CForm,div_ofNat_re,div_ofNat_im]
  simpa only [div_eq_mul_inv] using
    And.intro (hf.1.mul Form.half) (hf.2.mul Form.half)

theorem norm (hf : CForm f) : Form (fun x => Complex.normSq (f x)) := by
  simpa only [normSq_apply] using (hf.1.mul hf.1).add (hf.2.mul hf.2)

theorem triple {h : Vec ι → ℂ} (hf : CForm f) (hg : CForm g) (hh : CForm h) :
    VForm (fun x => Select.triple (f x) (g x) (h x)) := by
  intro i
  fin_cases i
  · exact hf.1
  · exact hf.2
  · exact hg.1
  · exact hg.2
  · exact hh.1
  · exact hh.2

end CForm

namespace Select
variable {p b : Vec ι → ℝ} {x : Vec ι → Vec (Fin 6)}

theorem inputs (hx : VForm x) : CForm (fun v => X (x v)) ∧
    CForm (fun v => Y (x v)) ∧ CForm (fun v => U (x v)) :=
  ⟨CForm.pair (hx 0) (hx 1),CForm.pair (hx 2) (hx 3),CForm.pair (hx 4) (hx 5)⟩

theorem field_form (hp : Form p) (hx : VForm x) :
    VForm (fun v => field (p v) (x v)) := by
  obtain ⟨hX,hY,hU⟩ := inputs hx
  exact CForm.triple (((CForm.ofReal Form.one).mul CForm.i).mul hX)
    (((CForm.ofReal hp).mul CForm.i).mul hY) (((CForm.i.mul hX).mul hU.sq).half)

theorem output_form (hb : Form b) (hx : VForm x) :
    VForm (fun v => output (b v) (x v)) := by
  obtain ⟨hX,hY,hU⟩ := inputs hx
  have ht := (hU.mul hY.conjugate).sub (CForm.ofReal hb)
  intro i
  fin_cases i
  · exact (((hX.norm.sub Form.one).pow 2).add ((hY.norm.sub Form.one).pow 2)).add
      ((((CForm.one.sub hX.half).mul hU).sub CForm.one).norm)
  · exact ht.1
  · exact ht.2

end Select

namespace Tests.Data
variable {N H : ℕ} (D : Data N H) {e p b : Vec ι → ℝ} {x : Vec ι → Vec (Extra N)}

theorem dynamic_form (he : Form e) (hp : Form p) (hx : VForm x) :
    VForm (fun v => D.dynamics (e v) (p v) (x v)) := by
  refine VForm.pair ?_ (Select.field_form hp hx.right)
  intro i
  exact ((Form.eval hx.left (D.base i)).add (he.mul (Form.eval hx.left (D.program i)))).add
    (hp.mul (Form.eval hx.left (D.number i)))

theorem output_form (hb : Form b) (hx : VForm x) :
    VForm (fun v => D.output (b v) (x v)) :=
  VForm.pair (fun i => Form.eval hx.left (D.test i)) (Select.output_form hb hx.right)


end Tests.Data
end Stability.Reward
