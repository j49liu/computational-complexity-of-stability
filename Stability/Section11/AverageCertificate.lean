import Stability.Section11.AverageEndpoint
import Stability.Section11.AveragePrefix
import Stability.Section11.AverageAnalytic

/-! # The finite Lyapunov certificate of Proposition 11.3

Soundness needs just a valid name and the endpoint growth condition.
For necessity we explicitly assume the analytic dependence needed
for the average and the isolated-zero power inequality. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power Set Filter Topology
variable {n e : ℕ} {F : Space n → Space n} {A : Multi n → Space n}

/-- The test uses only terms 0 through m in the candidate series. -/
def Test (G : Space n → Space n) (m : ℕ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ (Space n) ℝ, p.partialSum (m+1) 0 = 0 ∧
    ∃ a : ℝ, 0 < a ∧ Bounds (p.partialSum (m+1)) G a m

def Certificate (A : Multi n → Space n) : Prop :=
  ∃ k : ℕ, Test (truncated A (2*(k+1))) (2*(k+1))

theorem sound (h : ExactName (decoder n) e A F) (ha : Nonexpansion.Admissible F)
    (hc : Certificate A) : ODE.LAS F := by
  obtain ⟨k,p,_,a,hpos,hb⟩ := hc
  have hp := (cutoff_series p (2*(k+1)+1)).toHasFPowerSeriesOnBall.analyticAt
  apply las_of_bounds (admissible_ls ha) (half_pos hpos) hp
  apply change_field hp hpos hb
  apply (prefix_error h (2*(k+1))).neg_left.congr' _ (.refl _ _)
  exact Eventually.of_forall fun x => neg_sub _ _

/-- The isolated-zero form of the local Łojasiewicz inequality. -/
def IsolatedPower (n : ℕ) :=
  ∀ U : Space n → ℝ, AnalyticAt ℝ U 0 → U 0 = 0 →
    (∀ᶠ x in 𝓝 (0:Space n), x ≠ 0 → 0 < U x) →
    ∃ a : ℝ, 0 < a ∧ ∃ j : ℕ, ∀ᶠ x in 𝓝 (0:Space n), a*‖x‖^j ≤ U x

/-- Analytic dependence of the orbit average on the initial point
and of the squared radius on time. -/
def AnalyticData (F : Space n → Space n) :=
  ∃ Φ : Space n → ℝ → Space n, (∀ x, ODE.Solves F x (Φ x)) ∧
    AnalyticAt ℝ (energy Φ Nonexpansion.energy) 0 ∧
    ∀ x, AnalyticOnNhd ℝ (Nonexpansion.energy ∘ Φ x) (Ici 0)

theorem averaged_bounds (hl : IsolatedPower n) (hd : AnalyticData F)
    (hF : AnalyticAt ℝ F 0) (hf : LocallyLipschitz F) (ha : Nonexpansion.Admissible F) (hs : ODE.LAS F) :
    ∃ U : Space n → ℝ, AnalyticAt ℝ U 0 ∧ U 0 = 0 ∧
      ∃ a : ℝ, 0 < a ∧ ∃ j : ℕ, Bounds U F a (2*(j+1)) := by
  obtain ⟨Φ,hΦ,hu,hg⟩ := hd
  let V := Nonexpansion.energy (n := n)
  let U := energy Φ V
  obtain ⟨hv,hzero,hdom⟩ := energy_properties n
  have hz : F 0 = 0 := (ha.1 _).mpr rfl
  have hv0 : U 0 = 0 := by
    have h (t : ℝ) (ht : 0 ≤ t) : V (Φ 0 t) = 0 :=
      le_antisymm (((ha.2 0).2 _ (hΦ 0) t ht).trans_eq hzero) ((sq_nonneg _).trans (hdom _))
    unfold U energy
    calc
      _ = ∫ _t in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact h t ht.1
      _ = 0 := by simp
  obtain ⟨_,δ,hδ,hδ'⟩ := hs
  have hdec : ∀ᶠ x in 𝓝 (0:Space n), x ≠ 0 → 0 < U x ∧ 0 < -slope U F x := by
    filter_upwards [Metric.ball_mem_nhds (0:Space n) hδ,hu.eventually_analyticAt]
      with x hx hux
    intro hne
    obtain ⟨γ,hγ,ht⟩ := hδ' x (mem_ball_zero_iff.mp hx)
    have hconv : Tendsto (Φ x) atTop (𝓝 0) :=
      ht.congr' ((eventually_ge_atTop 0).mono fun t ht => hγ.unique (hΦ x) hf ht)
    have hflow (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : Φ (Φ x s) t = Φ x (s+t) :=
      (hΦ _).unique (forward_shift (hΦ x) hs) hf ht
    have hde : HasDerivWithinAt (Φ x) (F x) (Ici 0) 0 := by
      simpa only [(hΦ x).1] using (hΦ x).2 0 self_mem_Ici
    have hm : AntitoneOn (V ∘ Φ x) (Ici 0) :=
      fun _ hs _ _ hst => Endpoint.Bound.nonincreasing ha.2 (hΦ x) hs hst
    have he := strict_average (V := V) (Φ := Φ) (hΦ x).1 (hg x) hm hflow hde
      hux.differentiableAt.hasFDerivAt hv.continuousAt hzero
      ((sq_pos_of_pos (norm_pos_iff.mpr hne)).trans_le (hdom x))
      (fun y => (sq_nonneg _).trans (hdom y)) hconv
    exact ⟨he.1,neg_pos.mpr he.2⟩
  obtain ⟨a,h₁,i,hp⟩ := hl U hu hv0 (hdec.mono fun _ h hn => (h hn).1)
  have hv' : AnalyticAt ℝ (fun x => -slope U F x) 0 :=
    (((ContinuousLinearMap.id ℝ (Space n →L[ℝ] ℝ)).analyticAt_bilinear _).comp₂ hu.fderiv hF).neg
  obtain ⟨b,h₂,j,hq⟩ := hl _ hv' (by simp [slope,hz]) (hdec.mono fun _ h hn => (h hn).2)
  obtain ⟨c,hc,k,hk,ht⟩ := common_power (U := U) (f := F) h₁ h₂ hp hq
  exact ⟨U,hu,hv0,c,hc,k-1,by rwa [Nat.sub_add_cancel hk]⟩

theorem necessary (hl : IsolatedPower n) (hd : AnalyticData F)
    (h : ExactName (decoder n) e A F) (ha : Nonexpansion.Admissible F)
    (hs : ODE.LAS F) : Certificate A := by
  have hf := (entire_series h).analyticAt
  obtain ⟨U,⟨p,hp⟩,hu,a,hpos,k,hb⟩ := averaged_bounds hl hd hf h.locallyLipschitz ha hs
  obtain ⟨q,hq⟩ := hf
  obtain ⟨hc,hz,hb'⟩ := truncate hp hu hq ((ha.1 _).mpr rfl) hpos hb
  have hp' := hc.toHasFPowerSeriesOnBall.analyticAt
  have hfull := restore hp' hq (half_pos hpos) hb'
  exact ⟨k,p,hz,_,half_pos (half_pos (half_pos hpos)),
    change_field hp' (half_pos (half_pos hpos)) hfull (prefix_error h _)⟩

theorem certificate_iff (hl : IsolatedPower n) (hd : AnalyticData F)
    (h : ExactName (decoder n) e A F) (ha : Nonexpansion.Admissible F) :
    Certificate A ↔ ODE.LAS F := ⟨sound h ha,necessary hl hd h ha⟩

end Stability.Average
