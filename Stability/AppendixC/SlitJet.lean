import Stability.AppendixC.SlitClear

/-! # Preservation of jets in the cleared physical field

The forcing enters the cleared formula through a single complex value.
Treat that value as an independent input and use the higher chain rule
twice, first for the squaring map and then for the cleared polynomial. -/

noncomputable section
namespace Stability.Slit.Space
open scoped ContDiff NNReal ComplexConjugate
open Complex (I)

section
variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Only derivatives of order at most `k` enter the composition formula
through order `k`. -/
theorem jet_comp {f f' : U → V} {g g' : V → W} {k : ℕ}
    (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (hx : f 0 = f' 0)
    (he : ∀ i ≤ k, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i f' 0)
    (hh : ∀ i ≤ k, iteratedFDeriv ℝ i g (f' 0) = iteratedFDeriv ℝ i g' (f' 0)) :
    ∀ i ≤ k, iteratedFDeriv ℝ i (g ∘ f) 0 = iteratedFDeriv ℝ i (g' ∘ f') 0 := by
  intro i hi
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt (by simp),
    iteratedFDeriv_comp hg'.contDiffAt hf'.contDiffAt (by simp),hx]
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  have h₁ : ftaylorSeries ℝ g (f' 0) c.length = ftaylorSeries ℝ g' (f' 0) c.length :=
    hh _ (c.length_le.trans hi)
  have h₂ : (fun m => ftaylorSeries ℝ f 0 (c.partSize m)) =
      (fun m => ftaylorSeries ℝ f' 0 (c.partSize m)) :=
    funext fun m => he _ ((c.partSize_le m).trans hi)
  rw [h₁,h₂]

end

theorem series_jet {a : ℕ → ℂ} {F : ℂ → ℂ} {k : ℕ}
    (hs : ∀ z, HasSum (fun m => a m * z^m) (F z))
    (hz : ∀ i ≤ k, a i = 0) :
    ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ ∀ i ≤ k, iteratedFDeriv ℝ i F 0 = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro R
    apply p.le_radius_of_summable
    simpa [p,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow] using
      (hs (R:ℂ)).summable.norm
  have hh : HasFPowerSeriesOnBall F p 0 ⊤ := by
    refine ⟨hr.ge,ENNReal.zero_lt_top,?_⟩
    intro z _
    simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using hs z
  have hh' : HasFPowerSeriesOnBall F (p.restrictScalars ℝ) 0 ⊤ := hh.restrictScalars
  have hv (i) (hi : i ≤ k) : iteratedFDeriv ℝ i F 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hh'.iteratedFDeriv_eq_sum_of_completeSpace,zero_apply]
    apply Finset.sum_eq_zero
    intro σ _
    change (p i) (fun m => v (σ m)) = 0
    simp [p,hz i hi]
  have han := hh'.analyticOnNhd
  rw [Metric.eball_top] at han
  refine ⟨han.contDiff,?_,hv⟩
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),hv 0 (Nat.zero_le k),norm_zero]


/-- Treat the value of the forcing as an independent complex variable. -/
def evaluate (C : ℝ) (p : E × ℂ) := cleared C (fun _ => p.2) p.1

set_option maxHeartbeats 800000 in
theorem evaluate_contDiff (C : ℝ) : ContDiff ℝ ∞ (evaluate C) := by
  have hz : ContDiff ℝ ∞ (fun p : E × ℂ => p.1.1) := contDiff_fst.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : E × ℂ => p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun p : E × ℂ => p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hl : ContDiff ℝ ∞ (fun p : E × ℂ => (const p.1).L 0) := hz.norm_sq ℂ
  have ha : ContDiff ℝ ∞ (fun p : E × ℂ => (const p.1).A 0) := (hy.norm_sq ℂ).add (ht.pow 2)
  have hs : ContDiff ℝ ∞ (fun p : E × ℂ => (const p.1).s 0) := hl.add ha
  have hd : ContDiff ℝ ∞ (fun p : E × ℂ => (const p.1).D 0) := ha.add (hs.mul hl)
  have hp : ContDiff ℝ ∞ (fun p : E × ℂ => clearP C p.1) :=
    (((hs.mul hl).pow 8).neg.sub ((hs.pow 2).mul (hd.pow 8))).add
      ((((contDiff_const.mul ((hs.mul hl).pow 4)).mul (ht.pow 2)).mul hs).mul (hd.pow 3))
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hk : ContDiff ℝ ∞ (starRingEnd ℂ) := Complex.conjCLE.contDiff
  have hL := hc.comp hl
  have hA := hc.comp ha
  have hS := hc.comp hs
  have hD := hc.comp hd
  have hg : ContDiff ℝ ∞ (fun p : E × ℂ => clearG C p.1) :=
    (hc.comp (contDiff_const.mul hp)).add (contDiff_const.mul (hD.pow 8))
  have hv : ContDiff ℝ ∞ (fun p : E × ℂ => clearV C p.1) :=
    (((hS.pow 2).mul (hD.pow 4)).mul hL).mul hg
  have hw : ContDiff ℝ ∞ (fun p : E × ℂ => 1-I*p.2) :=
    contDiff_const.sub (contDiff_const.mul contDiff_snd)
  have hm : ContDiff ℝ ∞ (fun p : E × ℂ => clearM C (fun _ => p.2) p.1) :=
    ((((hS.mul (hD.pow 4)).add ((((hS.pow 4).mul hL).mul hA).mul (hk.comp (hz.pow 2)))).mul
      hg).mul hy).add ((((((hS.pow 2).mul (hD.pow 3)).mul hL).mul hg).mul hw).mul (hc.comp ht))
  have hμ : ContDiff ℝ ∞ (fun p : E × ℂ => clearMu C (fun _ => p.2) p.1) :=
    ((((hs.pow 3).add ((hs.pow 2).mul hl)).mul (hd.pow 4)).mul hp).sub (hy.inner ℝ hm)
  exact ((hv.div_const 2).mul hz).prodMk
    (((hμ.smul hy).add (ha.smul hm)).prodMk (hμ.mul ht))

theorem field_jet_complex (C : ℝ) {a : ℕ → ℂ} {F : ℂ → ℂ} {k : ℕ}
    (hs : ∀ z, HasSum (fun m => a m * z^m) (F z))
    (hz : ∀ i ≤ k, a i = 0) :
    ∀ i ≤ k, iteratedFDeriv ℝ i (field C F) 0 =
      iteratedFDeriv ℝ i (field C (fun _ => 0)) 0 := by
  obtain ⟨hf,hf₀,hfk⟩ := series_jet hs hz
  let u (x : E) := x.1^2
  have hu : ContDiff ℝ ∞ u := contDiff_fst.pow 2
  have hu₀ : u 0 = 0 := by simp [u]
  have h₀ : ContDiff ℝ ∞ (fun _ : ℂ => (0:ℂ)) := contDiff_const
  have hi : ContDiff ℝ ∞ (id : E → E) := contDiff_id
  have he := jet_comp (k := k) hu hu hf h₀ rfl (fun _ _ => rfl)
    (fun j hj => by rw [hu₀,hfk j hj,iteratedFDeriv_fun_zero]; rfl)
  rw [field_eq_cleared,field_eq_cleared]
  refine jet_comp (k := k) (hi.prodMk (hf.comp hu)) (hi.prodMk (h₀.comp hu))
    (evaluate_contDiff C) (evaluate_contDiff C) ?_ ?_ (fun _ _ => rfl)
  · simp [hu₀,hf₀]
  intro j hj
  rw [iteratedFDeriv_prodMk hi.contDiffAt (hf.comp hu).contDiffAt (by simp),
    iteratedFDeriv_prodMk hi.contDiffAt (h₀.comp hu).contDiffAt (by simp),he j hj]

theorem field_jet (C : ℝ) {a : ℕ → ℚ} {F : ℂ → ℂ} {k : ℕ}
    (hs : ∀ z, HasSum (fun m => (a m : ℂ) * z^m) (F z))
    (hz : ∀ i ≤ k, a i = 0) :
    ∀ i ≤ k, iteratedFDeriv ℝ i (field C F) 0 =
      iteratedFDeriv ℝ i (field C (fun _ => 0)) 0 :=
  field_jet_complex C hs (fun i hi => by simp [hz i hi])

end Stability.Slit.Space

