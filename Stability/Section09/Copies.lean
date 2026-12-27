import Stability.Section09.Transport

/-! # Pullback and lift on the two copies of the product -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

theorem chart_block {v : Point N H} (h : Balanced v) (i : Slot) :
    piece v (some i) = head v • piece (chart v) i := by
  change _ = head v • ((head v)⁻¹ • piece v (some i))
  rw [smul_inv_smul₀ h.nz]

theorem tail_deriv {v : ℝ → Point N H} {z : Point N H} {t : ℝ} (h : HasDerivAt v z t) :
    HasDerivAt (tail ∘ v) (tail z) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp h ⟨some i.1,i.2⟩

namespace Rotor
variable (A : Rotor N H) {v : Point N H}

theorem head_eq (e b : ℝ) (h : Balanced v) : piece (A.B e b v) none = 0 := by
  rw [A.top,h.stationary,zero_smul]

theorem tail_eq (e b : ℝ) (h : Balanced v) :
    tail (A.B e b v) = head v • A.core.Z e b (chart v) := by
  apply piece_ext
  intro i
  change piece (A.B e b v) (some i) = head v • piece (A.core.Z e b (chart v)) i
  rw [A.block,h.stationary,zero_smul,add_zero,project]
  rw [show size (piece v (some i)) = 1 from h (some i),one_smul]
  rw [inject,A.push_eq e b h]
  change head v • piece (A.core.Z e b (chart v)) i -
    prod (piece v (some i)) (head v • piece (A.core.Z e b (chart v)) i) • piece v (some i) = _
  rw [chart_block h i,smul_prod,prod_smul,A.core.tangent e b h.product i,mul_zero,mul_zero,
    zero_smul,sub_zero]

theorem Path.project {A : Rotor N H} {e : ℕ} {x : ℝ → Point N H}
    (hx : A.Path e x) (hb : ∀ t, Balanced (x t)) : A.core.Path e (chart ∘ x) := by
  refine ⟨fun t => (hb t).product,fun t => ?_⟩
  have hs (t : ℝ) : HasDerivAt (head ∘ x) 0 t :=
    (hasDerivAt_pi.mp (pieces_deriv.mp (hx.deriv t) none) ()).congr_deriv
      (congrFun (A.head_eq e _ (hb t)) ())
  have hv := tail_deriv (hx.deriv t)
  rw [vector,A.tail_eq _ _ (hb t)] at hv
  apply (((hs t).inv (hb t).nz).smul hv).congr_deriv
  simp only [Pi.inv_apply,Function.comp_apply,neg_zero,zero_div,zero_smul,add_zero,
    inv_smul_smul₀ (hb t).nz]

theorem lift {e : ℕ} {x : ℝ → State N H} (h : A.core.Path e x) :
    A.Path e (copy ∘ x) := by
  refine ⟨fun t => (balanced_copy (h.unit t)).sphere,fun t => pieces_deriv.mpr ?_⟩
  have hb := balanced_copy (h.unit t)
  rintro (_ | i)
  · rw [vector,Function.comp_apply,A.head_eq _ _ hb]
    exact hasDerivAt_const t (fun _ : Unit => (1:ℝ))
  · change HasDerivAt (fun s => piece (x s) i)
      (piece (tail (A.vector e (copy (x t)))) i) t
    rw [vector,A.tail_eq _ _ hb,head_copy,one_smul,chart_copy]
    exact pieces_deriv.mp (h.deriv t) i

theorem high {e j : ℕ} (hj : ¬U e j) :
    ∃ v, A.Path e v ∧ ratio (v 0) = scale j ∧
      ∀ t, weight (v t) = 1 ∧ 4 ≤ A.observe (v t) := by
  obtain ⟨x,hx,hh⟩ := A.core.high hj
  have hb t := balanced_copy (hx.unit t)
  refine ⟨copy ∘ x,A.lift hx,?_,fun t => ⟨(hb t).one,?_⟩⟩
  · rw [Function.comp_apply,ratio,(hb 0).reads,(hb 0).one,div_one,chart_copy]
    exact (hh 0).1
  · rw [Function.comp_apply,A.observe_eq (hb t),chart_copy]
    exact (hh t).2

end Rotor

end Angular
end Stability.Reward
