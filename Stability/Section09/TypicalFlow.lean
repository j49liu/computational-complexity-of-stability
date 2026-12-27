import Stability.Section09.CapExtract
import Stability.Section09.RealHorizon
import Stability.Section09.SLL.HGAS.Dynamics.FiniteFlowBidirectionallyRecurrentGenericZeroOrbit
import Stability.Section09.SLL.HGAS.Dynamics.ErgodicMaximizer

/-! # Testing an invariant average on a recurrent orbit -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X} {ν : InvariantProbabilityMeasure ϕ}

def obs {f : X → ℝ} (hf : Continuous f) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩

theorem ae_returns (ν : InvariantProbabilityMeasure ϕ) :
    ∀ᵐ x ∂(ν.measure : Measure X), Returns (fun t => ϕ t x) := by
  have hb := ν.reverse.ae_forwardRecurrentAt_zero
  rw [InvariantProbabilityMeasure.reverse_measure] at hb
  filter_upwards [ν.ae_forwardRecurrentAt_zero,hb] with x h h'
  exact ⟨h,h'⟩

theorem ae_avg (hν : IsErgodicInvariantProbability ϕ ν.measure)
    {f : X → ℝ} (hf : Continuous f) :
    ∀ᵐ x ∂(ν.measure : Measure X),
      Avg (fun t => f (ϕ t x)) (∫ y, f y ∂(ν.measure : Measure X)) := by
  filter_upwards [hν.ae_tendsto_integerOrbitAverage ν (obs hf)] with x h
  exact orbit_average (ϕ := ϕ) (obs hf) x h

theorem ae_typical [Fintype ι] (hν : IsErgodicInvariantProbability ϕ ν.measure)
    {w : X → ℝ} {g : X → Vec ι} (hw : Continuous w) (hg : Continuous g)
    (hp : 0 < ∫ y, w y ∂(ν.measure : Measure X)) :
    ∀ᵐ x ∂(ν.measure : Measure X),
      Typical (fun t => w (ϕ t x)) (fun t => g (ϕ t x)) := by
  have hr : IsErgodicInvariantProbability ϕ.reverse ν.reverse.measure := by
    rw [InvariantProbabilityMeasure.reverse_measure]
    exact hν.reverse
  have hb := ae_avg (ν := ν.reverse) hr hw
  rw [InvariantProbabilityMeasure.reverse_measure] at hb
  have ha : ∀ᵐ x ∂(ν.measure : Measure X), ∀ i : ι,
      Avg (fun t => g (ϕ t x) i) (∫ y, g y i ∂(ν.measure : Measure X)) :=
    ae_all_iff.mpr fun i => ae_avg (ν := ν) hν ((continuous_apply i).comp hg)
  filter_upwards [ae_avg (ν := ν) hν hw,hb,ha] with x h h' h''
  exact ⟨⟨_,hp,h,h'⟩,fun i => ⟨_,h'' i⟩⟩

theorem find_high {R : X → ℝ} {c : ℝ} (hR : Continuous R)
    (hl : c < observableAverage (obs hR) ν.measure)
    {p : X → Prop} (hp : ∀ᵐ x ∂(ν.measure : Measure X), p x) :
    ∃ x, c < R x ∧ p x := by
  by_contra! h
  have hh : R ≤ᵐ[(ν.measure : Measure X)] fun _ => c := by
    filter_upwards [hp] with x hx
    exact le_of_not_gt (fun he => h x he hx)
  have hi := integral_mono_ae (ν.integrable_boundedContinuous (obs hR))
    (integrable_const c) hh
  rw [integral_const,probReal_univ,one_smul] at hi
  exact hl.not_ge hi

theorem test_invariant [Fintype ι] (ϕ : Flow ℝ X)
    {R w : X → ℝ} {g : X → Vec ι} {c : ℝ}
    (hR : Continuous R) (hw : Continuous w) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ w x)
    (hp : ∀ x, c < R x → Returns (fun t => ϕ t x) → 0 < w x)
    (ht : ∀ x, c < R x → Returns (fun t => ϕ t x) →
      Typical (fun t => w (ϕ t x)) (fun t => g (ϕ t x)) → False)
    (μ : InvariantProbabilityMeasure ϕ) :
    observableAverage (obs hR) μ.measure ≤ c := by
  have : Nonempty X := ⟨(ae_returns μ).exists.choose⟩
  refine invariantAverage_le_of_forall_ergodic ϕ (obs hR) (fun ν hν => ?_) μ
  by_contra! hl
  have hw' : 0 < ∫ y, w y ∂(ν.measure : Measure X) := by
    refine (integral_nonneg hn).lt_of_ne (fun he => ?_)
    have hz := (integral_eq_zero_iff_of_nonneg hn (ν.integrable_boundedContinuous
      (obs hw))).mp he.symm
    obtain ⟨x,hx,hr,hz⟩ := find_high (ν := ν) hR hl ((ae_returns ν).and hz)
    exact (hp x hx hr).ne' hz
  obtain ⟨x,hx,hr,hg'⟩ := find_high (ν := ν) hR hl
    ((ae_returns ν).and (ae_typical (ν := ν) hν hw hg hw'))
  exact ht x hx hr hg'

end Stability.Reward
