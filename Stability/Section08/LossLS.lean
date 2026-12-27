import Stability.Section08.BalanceLS
import Stability.Section08.LossPrint
import Stability.Section11.GaussianTransfer

/-! # A degree-raising reduction for fields with a radial loss bound

One scalar coordinate suffices. Only the first component of the
second polynomial list is used. -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Pad Power
variable {n d i k : ℕ}

def loss (n k : ℕ) (x : Space n) := (Poly.field n k x).1 0

def Valid (n d i k : ℕ) :=
  Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧
  (∀ (c : ℝ) x, loss n k (c • x) = c^(d+1) * loss n k x) ∧
  (∀ x, 0 ≤ loss n k x) ∧ Nonempty (Energy (Poly.field n i) (loss n k))

theorem loss_smooth : ContDiff ℝ 1 (loss n k) := by
  have h : ContDiff ℝ 1 (Poly.field n k) :=
    (Gaussian.smooth_list _).of_le (by simp)
  exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp h.fst

theorem polynomial_iff (h : Valid n d i k) :
    ODE.LS (field (Poly.field n i) (loss n k)) ↔ Controlled (Poly.field n i) (loss n k) := by
  obtain ⟨_,_,hk,hp,⟨H⟩⟩ := h
  have hz : loss n k 0 = 0 := by simpa using hk 0 0
  have hc : ContDiff ℝ 1 (Poly.field n i) := (Gaussian.smooth_list _).of_le (by simp)
  have hG : ContDiff ℝ 1 (field (Poly.field n i) (loss n k)) :=
    (contDiff_snd.smul (hc.comp contDiff_fst)).prodMk (loss_smooth.comp contDiff_fst)
  exact H.ls_iff hc.locallyLipschitz loss_smooth.continuous hp hz hG.locallyLipschitz

theorem reduction (n : ℕ) (hd : 0 < d) :
    ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧ ∀ i k, Valid n d i k →
      Poly.Domain (n+1) (d+1) (g i k) ∧ Homogeneous (d+1) (Poly.field (n+1) (g i k)) ∧
      (ODE.LS (Poly.field (n+1) (g i k)) ↔ Controlled (Poly.field n i) (loss n k)) := by
  obtain ⟨g,hg,hs⟩ := loss_print (n := n) hd
  refine ⟨g,hg,fun i k h => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hs i k h.1 h.2.1 h.2.2.1
  exact ⟨ha,hb,hc.trans (polynomial_iff h)⟩

theorem Controlled.ls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} (h : Controlled f V) (hf : LocallyLipschitz f) :
    ODE.LS f := by
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := h ε he
  refine ⟨δ,hδ,fun p hp => ?_⟩
  obtain ⟨v,hv,hb⟩ := hs p hp
  exact ⟨⟨v,hv⟩,fun w hw t ht => (hw.unique hv hf ht).symm ▸ (hb t ht).1⟩

end Stability.Uniform.Balance
