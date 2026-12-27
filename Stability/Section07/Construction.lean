import Stability.Section07.Directions
import Stability.Section07.Model
import Stability.Section07.Jet
import Stability.Section07.Template
import Stability.Section07.RunSpace

/-! From a finite physical polynomial table and its chart data to the
two reductions of Section 4. The chart and symbolic obligations in
Network remain explicit. No oracle for the input parameter is used. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Scalar Numeric Rates PortWalk

variable {n d e : ℕ} {K : ℝ}

/-- An instance of the physical equation with an itinerary and the
selected chart trajectories. -/
structure Instance (e : ℕ) (K : ℝ) (F : Space n → Space n) where
  law : Law F
  high : 2 ≤ law.d
  regular : ContinuousAt law.T 0
  frame : Frame e K
  budget : Budget
  geometry : Network law frame budget

namespace Instance
variable {F : Space n → Space n} (I : Instance e K F)

theorem model (hf : LocallyLipschitz F) :
    Model F radius K I.frame.S (RunSpace.machine e) :=
  I.geometry.model hf _

include I in
theorem restricted (hf : LocallyLipschitz F) : Restricted K F := by
  have hm := I.model hf
  refine ⟨I.law.equilibrium,I.law.linearization I.high I.regular,
    fun x => ⟨hm.exists_sol x,fun u hu t ht => ?_⟩⟩
  simpa only [hu.1] using hm.growth hu le_rfl ht

include I in
theorem attraction (hf : LocallyLipschitz F) :
    (ODE.LAS F ↔ Index.Cofinite e) ∧ (ODE.GAS F ↔ Index.Total e) :=
  ⟨(I.model hf).las,(I.model hf).gas⟩

end Instance

/-- A computable list family needs only its degree and the physical
and chart identities. The local Lipschitz bound comes from the lists. -/
theorem attraction_of_tables {g : ℕ → Poly.Table n} (hg : Computable g)
    (hd : ∀ e, Poly.ExactDegree d (g e))
    (h : ∀ e, Nonempty (Instance e K (Poly.eval (g e)))) :
    AttractionConstruction n d K := by
  refine ⟨fun e => Poly.encode (g e),(Poly.encode_pr n).to_comp.comp hg,fun e => ?_⟩
  obtain ⟨I⟩ := h e
  have hf : LocallyLipschitz (Poly.eval (g e)) := by
    simpa only [Poly.decode_encode] using (Poly.name n (Poly.encode (g e))).locallyLipschitz
  simp only [Poly.Domain,Poly.field,Poly.decode_encode]
  exact ⟨⟨I.law.zero,hd e⟩,I.law.equilibrium,I.law.linearization I.high I.regular,
    _,_,I.model hf⟩

/-- The only varying scalar in the template is the rational
approximation to the inspection scale. -/
theorem attraction_of_template (m : ℕ) (l : Template.Table n)
    (hd : ∀ e, Poly.ExactDegree d (Template.specialize l (Parameter.code m e)))
    (h : ∀ e, Nonempty (Instance e K (Template.eval l (val (Parameter.code m e))))) :
    AttractionConstruction n d K := by
  apply attraction_of_tables ((Template.specialize_pr l).comp (Parameter.code_pr m)).to_comp hd
  intro e
  rw [Template.evaluate]
  exact h e

/-- The output programs and both promise-preserving equivalences. -/
theorem template_family (m : ℕ) (l : Template.Table n)
    (hd : ∀ e, Poly.ExactDegree d (Template.specialize l (Parameter.code m e)))
    (h : ∀ e, Nonempty (Instance e K (Template.eval l (val (Parameter.code m e))))) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
      Restricted K (Poly.field n (g e)) ∧
      (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e) :=
  (attraction_of_template m l hd h).family

end Stability.Radial

namespace Stability.Radial
open Plane Pad Power Euler Scalar Numeric Rates Filter Topology Set Real

/-- Shared numerical parameters of the tests. The inspected length
may depend on e, and the rational approximation method is uniform. -/
structure Constants (K : ℝ) where
  m : ℕ
  δ : ℝ
  w : ℝ
  T : ℕ → ℕ → ℕ
  inc : ∀ e, StrictMono (T e)
  positive : 0 < δ
  small : δ < 1/100
  turn : 0 < w
  short : w < δ/100
  large : 1000 < Parameter.base ^ m
  accurate : 1 / (Parameter.base ^ m)^2 < δ/500
  margin : exp (6*w) * sqrt ((1+δ)/(1-δ)) < K

theorem large_power {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (b : ℕ) :
    ∃ m : ℕ, 1000 < Parameter.base ^ m ∧ 1 / (Parameter.base ^ m)^2 < δ/500 ∧
      b / (Parameter.base ^ m - 1) < η/10 := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show 1 < Parameter.base by
    unfold Parameter.base
    linarith [sqrt_nonneg 2])
  obtain ⟨m,h₁,h₂,h₃⟩ := ((h.eventually (eventually_gt_atTop (1000:ℝ))).and
    ((h.eventually (eventually_gt_atTop (500/δ))).and
    (h.eventually (eventually_gt_atTop (10*b/η+1))))).exists
  refine ⟨m,h₁,?_,?_⟩
  · have hp : 0 < Parameter.base ^ m := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h₄ : Parameter.base ^ m ≤ (Parameter.base ^ m)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₄ hδ.le,(div_lt_iff₀ hδ).mp h₂]
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have h₄ : 10*b/η < Parameter.base ^ m - 1 := by linarith
    linarith [(div_lt_iff₀ hη).mp h₄]

variable {n d : ℕ} {K : ℝ}

def Constants.frame (C : Constants K) (e : ℕ) : Frame e K where
  δ := C.δ
  w := C.w
  R := Parameter.base ^ C.m
  a := val (Parameter.code C.m e)
  T := C.T e
  inc := C.inc e
  positive := C.positive
  small := C.small
  turn := C.turn
  short := C.short
  large := C.large
  margin := C.margin
  near₁ := (Parameter.admissible C.large e).1
  near₂ := (Parameter.admissible C.large e).2

theorem Constants.relative (C : Constants K) (e : ℕ) :
    |(C.frame e).a / Angle.scale 1 (C.frame e).R e - 1| < C.δ/500 :=
  (Parameter.relative C.large e).trans_lt C.accurate

/-- Inputs still required of the chart construction. The common
table describes the physical field before the rational parameter is
substituted. The two orbit conditions refer only to the geometric
observations and times before applying the radial estimates. -/
structure ChartFamily (n d : ℕ) (K : ℝ) where
  C : Constants K
  b : Budget
  table : Template.Table n
  V : ℕ → Sphere n
  identity : ∀ e, Template.eval table (val (Parameter.code C.m e)) = (V e).field
  exact : ∀ e, Poly.ExactDegree d (Template.specialize table (Parameter.code C.m e))
  exponent : ∀ e, b.threshold (Parameter.base ^ C.m) C.w (V e).γ (V e).d (V e).J
    (by linarith [C.large]) C.turn (V e).damp ≤ (V e).k
  readings : ∀ e x u, ODE.Solves (V e).field x u → x ≠ 0 → radius x ≤ 1 →
    ∃ z ∈ Icc 0 C.w, (C.frame e).Itinerary u ((V e).law.phase u z)
  selected : ∀ e i, ¬ Universal.U e i → ∃ x z, radius x ^ 2 = (C.frame e).S.q i ∧
    ∀ u, ODE.Solves (V e).field x u →
      ∃ σ, Chart (V e).law (C.frame e) b i u ((V e).law.phase u z) σ

namespace ChartFamily
variable (D : ChartFamily n d K)

def instanceAt (e : ℕ) : Instance e K (D.V e).field where
  law := (D.V e).law
  high := (D.V e).high
  regular := (D.V e).regular
  frame := D.C.frame e
  budget := D.b
  geometry := ⟨parity_cont _ _ _,D.exponent e,D.readings e,D.selected e⟩

include D in
theorem construction : AttractionConstruction n d K := by
  apply attraction_of_template D.C.m D.table D.exact
  intro e
  rw [D.identity]
  exact ⟨D.instanceAt e⟩

include D in
theorem classifications :
    CompleteOn SigmaThree (Promised n d K) (fun e => ODE.LAS (Poly.field n e)) ∧
    CompleteOn PiTwo (Promised n d K) (fun e => ODE.GAS (Poly.field n e)) :=
  D.construction.promised

end ChartFamily
end Stability.Radial

namespace Stability.Radial
open Plane Pad Power Euler Set
variable {n e : ℕ} {K : ℝ}

/-- In applying the general theorem, it suffices to recover a symbolic
itinerary on starts in the nondegenerate region with upward cuts.
The second alternative tests only the sign of the velocity at the
first level. The third covers fixed directions. -/
theorem Sphere.readings (V : Sphere n) (B : Frame e K)
    (hf : LocallyLipschitz V.field) (hp : ContinuousOn V.P {x | x ≠ 0})
    (h : ∀ x u, ODE.Solves V.field x u → x ≠ 0 → radius x ≤ 1 → coord x V.w ≠ 0 →
      ∃ z ∈ Icc 0 B.w, B.Itinerary u (V.law.phase u z) ∨
        (z < B.w ∧ ∀ t, 0 < t → V.law.phase u z t = B.w → V.law.angular (u t) < 0) ∨
        (∀ t, 0 ≤ t → V.law.β (u t) = 0)) :
    ∀ x u, ODE.Solves V.field x u → x ≠ 0 → radius x ≤ 1 →
      ∃ z ∈ Icc 0 B.w, B.Itinerary u (V.law.phase u z) := by
  intro x u hu hx hr
  by_cases hw : coord x V.w = 0
  · exact ⟨0,⟨le_rfl,B.turn.le⟩,V.equatorial B hf hp hu hx hw⟩
  obtain ⟨z,hz,ht⟩ := h x u hu hx hr hw
  refine ⟨z,hz,?_⟩
  rcases ht with h₁|⟨h₂,h₃⟩|h₄
  · exact h₁
  · exact B.negative (V.law.angle hf (parity_cont _ _ _) hu hx hr z)
      (by simpa using h₂) h₃
  have hv (t : ℝ) : V.law.angular (u (max t 0)) = 0 := by
    rw [Law.angular,h₄ _ (le_max_right _ _),mul_zero,mul_zero]
  exact B.no_epoch fun t _ => by simpa [Law.phase,hv] using hz.2

end Stability.Radial
