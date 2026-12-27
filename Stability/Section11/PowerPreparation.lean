import Stability.Section11.PowerCoefficients
import Plane.GrowthPreparation

/-! The induction step in coordinates where the last variable is regular. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
  {c : E → Fin m → ℝ} {r : Rate} {z : ℕ → E × ℝ}

theorem repair_monic (H : Repair E) (hc : AnalyticAt ℝ c 0) (hz : Tendsto z along (𝓝 0))
    (he : Flat r (fun i => monic (c (z i).1) (z i).2)) :
    ∃ w : ℕ → E × ℝ, Flat r (fun i => w i - z i) ∧
      ∀ᶠ i in along, monic (c (w i).1) (w i).2 = 0 := by
  obtain ⟨y,hy,hg⟩ := repair_tests H hz.fst_nhds r (tests (rootFormula m))
    (fun p x => QE.read (assign (c x)) p) (analytic_test hc)
  have hd : Flat r (fun i => (y i,(z i).2) - z i) := by
    have he' : Flat r (fun i => (z i).2 - (z i).2) := by simpa using Flat.zero r ℝ
    exact hy.pair he'
  have hp := hd.transport hz (analytic_monic hc) he
  let ρ : ℕ → QE.Env := fun i => assign (c (y i))
  have hp' : Flat r (fun i => monic (coeffs m (ρ i)) (z i).2) := by
    simpa only [ρ,coeffs_assign] using hp
  have ht : ∀ᶠ i in along, |(z i).2| < 1 :=
    hz.snd_nhds.abs.eventually_lt_const (by simp)
  obtain ⟨v,hv,hv'⟩ := exact_root (ρ := ρ) ht hg hp'
  refine ⟨fun i => (y i,v i),hy.pair hv,?_⟩
  simpa only [ρ,coeffs_assign] using hv'

theorem repair_prepared (H : Repair E) {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hv : ¬ (fun t => f (0,t)) =ᶠ[𝓝 0] 0) (hz : Tendsto z along (𝓝 0))
    (he : Flat r (fun i => f (z i))) :
    ∃ w : ℕ → E × ℝ, Flat r (fun i => w i - z i) ∧ ∀ᶠ i in along, f (w i) = 0 := by
  obtain ⟨m,c,u,hc,_,hu,hne,hf'⟩ := Plane.Growth.exists_weierstrass (a := 0) hf hv
  have hlim : Tendsto (fun i => u (z i)) along (𝓝 (u 0)) := hu.continuousAt.tendsto.comp hz
  have hp : Flat r (fun i => monic (c (z i).1) (z i).2) := by
    apply (he.times (hlim.inv₀ hne)).congr
    filter_upwards [hz.eventually hf',hlim.eventually_ne hne] with i hi hj
    rw [hi,mul_inv_cancel_right₀ hj]
    rfl
  obtain ⟨w,hw,hw'⟩ := repair_monic H hc hz hp
  refine ⟨w,hw,?_⟩
  filter_upwards [(hw.near hz).eventually hf',hw'] with i hi hj
  exact hi.trans (mul_eq_zero_of_left hj _)


end Stability.PowerBound
