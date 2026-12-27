import Stability.Section11.GaussianTransfer
import Stability.Section01.Padding

/-! # Padding by a power sink preserves low-order vanishing derivatives

The derivative statement needs only a first derivative at zero.
The finite-jet statement also covers the value of the field at zero.
Neither argument requires a parity assumption on the exponent. -/
noncomputable section
namespace Stability.Padding
open Plane Pad Power
open scoped ContDiff

variable {n m k : ℕ} {F : Space n → Space n}

private def original (n : ℕ) : Space (n+1) →L[ℝ] Space n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (split n).toContinuousLinearMap

private def extra (n : ℕ) : Space (n+1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin (n+1))).comp (ContinuousLinearMap.snd ℝ _ _)

private def negative : ℝ →L[ℝ] Extra 1 :=
  ContinuousLinearMap.pi (fun _ : Fin 1 => -ContinuousLinearMap.id ℝ ℝ)

private theorem power_zero {j : ℕ} (hj : j < m) :
    iteratedFDeriv ℝ j (fun x : ℝ => x^m) 0 = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,iteratedDeriv_pow,
    zero_pow (Nat.sub_pos_of_lt hj).ne',mul_zero,smul_zero]
  rfl

private theorem extra_zero {j : ℕ} (hj : j < m) :
    iteratedFDeriv ℝ j (negative ∘ (fun t : ℝ => t^m) ∘ extra n) 0 = 0 := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ => t^m) := by fun_prop
  rw [negative.iteratedFDeriv_comp_left (hp.comp (extra n).contDiff).contDiffAt (by simp),
    (extra n).iteratedFDeriv_comp_right hp _ (by simp),map_zero,power_zero hj]
  apply ContinuousMultilinearMap.ext
  intro v
  exact negative.map_zero

theorem extend_jet (hf : ContDiff ℝ ∞ F) (hF : Gaussian.ZeroJet k F) (hm : k < m) :
    Gaussian.ZeroJet k (fun x : Space (n+1) => (split n).symm
      (F (split n x).1, fun _ : Fin 1 => -((x.2 0)^m))) := by
  let A := F ∘ original n
  let B := negative ∘ (fun t : ℝ => t^m) ∘ extra n
  have ha : ContDiff ℝ ∞ A := hf.comp (original n).contDiff
  have hb : ContDiff ℝ ∞ B :=
    negative.contDiff.comp (contDiff_id.pow m |>.comp (extra n).contDiff)
  intro j hj
  have ha' : iteratedFDeriv ℝ j A 0 = 0 := by
    unfold A
    rw [(original n).iteratedFDeriv_comp_right hf _ (by simp),map_zero,hF _ hj]
    rfl
  have hb' : iteratedFDeriv ℝ j B 0 = 0 := extra_zero (lt_of_le_of_lt hj hm)
  change iteratedFDeriv ℝ j ((split n).symm ∘ fun x => (A x,B x)) 0 = 0
  rw [(split n).symm.iteratedFDeriv_comp_left,
    iteratedFDeriv_prodMk ha.contDiffAt hb.contDiffAt (by simp),ha',hb']
  apply ContinuousMultilinearMap.ext
  intro v
  exact (split n).symm.map_zero

theorem extend_deriv (hF : HasFDerivAt F (0 : Space n →L[ℝ] Space n) 0) (hm : 1 < m) :
    HasFDerivAt (fun x : Space (n+1) => (split n).symm
      (F (split n x).1, fun _ : Fin 1 => -((x.2 0)^m)))
      (0 : Space (n+1) →L[ℝ] Space (n+1)) 0 := by
  have ha : HasFDerivAt (F ∘ original n) (0 : Space (n+1) →L[ℝ] Space n) 0 := by
    have h : HasFDerivAt F (0 : Space n →L[ℝ] Space n) (original n 0) := by
      rwa [map_zero]
    simpa only [ContinuousLinearMap.zero_comp] using h.comp 0 (original n).hasFDerivAt
  have hb : HasFDerivAt (fun x => extra n x ^ m) (0 : Space (n+1) →L[ℝ] ℝ) 0 := by
    simpa only [map_zero,zero_pow (Nat.sub_pos_of_lt hm).ne',smul_zero,zero_smul]
      using ((extra n).hasFDerivAt (x := 0)).pow m
  have hc := ha.prodMk (negative.hasFDerivAt.comp 0 hb)
  have hd := (split n).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hc
  rw [ContinuousLinearMap.comp_zero,show (0 : Space (n+1) →L[ℝ] Space n).prod
    (0 : Space (n+1) →L[ℝ] Extra 1) = 0 from rfl,ContinuousLinearMap.comp_zero] at hd
  exact hd

end Stability.Padding
