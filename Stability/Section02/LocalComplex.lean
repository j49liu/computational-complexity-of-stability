import Stability.Section02.LocalConvergence

/-! # Complexification of the local Taylor decoder

The sup norm on complex coordinates gives exactly the open polydisc.
A finite tail certificate at radius r bounds the norms of the complete
homogeneous pieces of the complex series with weights r^d. -/
noncomputable section
namespace Stability.Complexification
open Plane Pad Power LocalTaylor
open scoped NNReal ENNReal

abbrev V (n : ℕ) := Fin (n+2) → ℂ

variable {n d : ℕ} {A : Multi n → Space n} {r : ℝ}

def embed (n : ℕ) : Space n →L[ℝ] V n :=
  ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj i).comp (sep n).symm.toContinuousLinearEquiv.toContinuousLinearMap))

def realPart (n : ℕ) : V n →L[ℝ] Space n :=
  (sep n).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)))

@[simp] theorem embed_apply (x : Space n) (i : Fin (n+2)) :
    embed n x i = ((sep n).symm x i : ℂ) := rfl

@[simp] theorem realPart_embed (x : Space n) : realPart n (embed n x) = x :=
  (sep n).apply_symm_apply _

@[simp] theorem embed_norm (x : Space n) : ‖embed n x‖ = ‖x‖ := by
  rw [← (sep n).symm.norm_map x]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [embed_apply,Complex.norm_real]
    exact norm_le_pi_norm _ i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [embed_apply,Complex.norm_real] using norm_le_pi_norm (embed n x) i

def mono (z : V n) (k : Multi n) := ∏ i, z i ^ multiVec k i

@[simp] theorem mono_embed (x : Space n) (k : Multi n) :
    mono (embed n x) k = (monomial x k : ℂ) := by
  simp only [mono,embed_apply,mono_vec,Complex.ofReal_prod,Complex.ofReal_pow]

def term (A : Multi n → Space n) (z : V n) (k : Multi n) := mono z k • embed n (A k)

def value (A : Multi n → Space n) (z : V n) := ∑' k, term A z k

theorem restrict {x y : Space n} (h : HasSum (fun k => monomial x k • A k) y) :
    value A (embed n x) = embed n y := by
  apply HasSum.tsum_eq
  refine (h.mapL (embed n)).congr_fun ?_
  intro k
  simp only [term,map_smul,mono_embed,Complex.coe_smul]

theorem weighted (h : Summable (fun k => r ^ degree k * ‖A k‖)) {z : V n}
    (hz : ‖z‖ ≤ r) : Summable (term A z) := by
  apply Summable.of_norm_bounded h
  intro k
  rw [term,norm_smul,embed_norm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mono,norm_prod,degree_vec,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans hz) _

private def slots (k : Multi n) (h : degree k = d) :
    Fin d ≃ (Σ i, Fin (multiVec k i)) :=
  (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma,degree_vec] using h)).symm

private def piece (A : Multi n → Space n) (d : ℕ) (k : {k : Multi n // degree k = d}) :
    V n [×d]→L[ℂ] V n :=
  ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin d) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (slots k.val k.property j).1)).smulRight (embed n (A k.val))

private theorem piece_apply (A : Multi n → Space n) (d : ℕ) (k : {k : Multi n // degree k = d})
    (z : V n) : piece A d k (fun _ => z) = term A z k.val := by
  change (∏ j, z (slots k.val k.property j).1) • embed n (A k.val) = _
  rw [(slots k.val k.property).prod_comp (fun u => z u.1),Fintype.prod_sigma,term,mono]
  simp

private theorem piece_norm (A : Multi n → Space n) (d : ℕ) (k : {k : Multi n // degree k = d}) :
    ‖piece A d k‖ ≤ ‖A k.val‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖(∏ j, x j (slots k.val k.property j).1) • embed n (A k.val)‖ ≤ _
  rw [norm_smul,embed_norm,mul_comm,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _)

private instance finite_piece (n d : ℕ) : Finite {k : Multi n // degree k = d} := by
  let f : {k : Multi n // degree k = d} → Fin (cut n (d+1)) := fun k =>
    ⟨(enumerate n).symm k.val,by
      by_contra! he
      have h := cut_le n (d+1) _ he
      rw [Equiv.apply_symm_apply,k.property] at h
      omega⟩
  exact Finite.of_injective f (fun _ _ h =>
    Subtype.ext ((enumerate n).symm.injective (congrArg Fin.val h)))

def series (A : Multi n → Space n) : FormalMultilinearSeries ℂ (V n) (V n) :=
  fun d => ∑' k, piece A d k

theorem onBall (h : Summable (fun k => r ^ degree k * ‖A k‖)) (hr : 0 < r) :
    HasFPowerSeriesOnBall (value A) (series A) 0 (ENNReal.ofReal r) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
  refine ⟨(series A).le_radius_of_summable ?_,ENNReal.coe_pos.mpr hr,?_⟩
  · change Summable (fun d => ‖series A d‖ * r^d)
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h.hasSum.tsum_fiberwise degree).summable
    intro d
    have hs : Summable (fun k => ‖piece A d k‖) := Summable.of_finite
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (by positivity)).trans ?_
    rw [← tsum_mul_right]
    refine (hs.mul_right _).tsum_le_tsum ?_ (h.subtype (fun k => degree k = d))
    intro k
    change ‖piece A d k‖ * r^d ≤ r^(degree k.val) * ‖A k.val‖
    rw [k.property,mul_comm (r^d)]
    exact mul_le_mul_of_nonneg_right (piece_norm _ _ _) (by positivity)
  intro z hz
  rw [mem_eball_zero_iff,enorm_lt_coe] at hz
  rw [zero_add]
  refine ((weighted h hz.le).hasSum.tsum_fiberwise degree).congr_fun ?_
  intro d
  have hp := ContinuousMultilinearMap.hasSum_eval
    (show Summable (piece A d) from Summable.of_finite).hasSum (fun _ => z)
  simpa only [series,piece_apply] using! hp.tsum_eq.symm

theorem analyticAt (h : Summable (fun k => r ^ degree k * ‖A k‖)) {z : V n}
    (hz : ‖z‖ < r) : AnalyticAt ℂ (value A) z := by
  have hr := (norm_nonneg _).trans_lt hz
  apply (onBall h hr).analyticAt_of_mem
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le,mem_eball_zero_iff,enorm_lt_coe]
  exact hz

end Stability.Complexification
