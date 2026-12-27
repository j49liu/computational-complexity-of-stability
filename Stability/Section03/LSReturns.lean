import Stability.Section03.LSSigns
import Stability.Section03.LSConstruction

/-! Connecting the clock score to the finite-turn tests in Pulses.lean.
The hypotheses in Returns are finite-interval bounds for a candidate
flow. They do not distinguish whether all rows are finite. -/
noncomputable section
namespace Stability.Pulses
open Plane Set Filter Rows

variable {E : Type} [NormedAddCommGroup E]

/-- Data for reading a trajectory at successive crossings. The first
and last incomplete turns each cost at most η/4 in the radial coordinate.
A partial turn with no intermediate crossing can use m = 0. -/
def Along (G : ℝ → ℝ → ℝ) (C μ η x y : ℝ) :=
  ∃ (s φ : ℕ → ℝ) (m : ℕ), s 0 - x ≤ η / 4 ∧ y - s m ≤ η / 4 ∧
    ∀ i < m, s i ∈ Icc η 1 ∧
      |s (i+1) - s i - μ * (C * G (s i) (φ i))| ≤ μ / 2

/-- The clock starts at phase zero. This one-turn rule needs to hold
only while the radial variable is in [x(0),1). -/
def AtSection (G : ℝ → ℝ → ℝ) (C μ ρ : ℝ) (x : ℝ → ℝ) :=
  ∃ R : ℕ → ℝ → ℝ → Prop, R 0 0 0 ∧
    ∀ n t φ, n < ⌈3 / μ⌉₊ → R n t φ → 0 ≤ t → x t ∈ Ico (x 0) 1 → |φ| ≤ ρ →
      ∃ s ψ, t < s ∧ R (n+1) s ψ ∧ |x s - x t - μ * (C * G (x t) φ)| ≤ μ / 2 ∧
        |ψ - φ| ≤ μ * ρ / 4

/-- Finite-turn and norm conditions for a flow with radial observable X.
The clock parameter in the last condition is quantified universally. -/
structure Returns (G : ℝ → ℝ → ℝ → ℝ) (J : ℕ) (f : Evolution E) (X : E → ℝ) : Prop where
  continuous : Continuous X
  zero : X 0 = 0
  bound : ∀ u t, 0 ≤ t → f.live u t →
    ‖f.run u t‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + X (f.run u t)
  passage : ∀ η ∈ Ioo (0:ℝ) (1 / 4), ∀ B : ℝ,
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, ‖u‖ < δ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → f.live u b →
      MapsTo (X ∘ f.run u) (Icc a b) (Icc η (2 * η)) →
      ∃ T C μ : ℝ, B ≤ T ∧ 1 ≤ C ∧ 0 < μ ∧
        Along (G T) C μ η (X (f.run u a)) (X (f.run u b))
  launch : ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    ∃ (u : E) (C μ : ℝ), ‖u‖ < δ ∧ 0 ≤ X u ∧ 1 ≤ C ∧ μ ∈ Ioc (0:ℝ) 1 ∧
      ((∀ t, 0 ≤ t → f.live u t) → AtSection (G T) C μ (1 / T^J) (X ∘ f.run u))

variable {G : ℝ → ℝ → ℝ → ℝ} {J e : ℕ} {f : Evolution E} {X : E → ℝ}

theorem Returns.estimates (h : Returns G J f X)
    (hfin : FiniteRows e → ∀ η : ℝ, 0 < η →
      ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, η ≤ x → ∀ φ : ℝ, G T x φ ≤ -1)
    (hinf : ¬ FiniteRows e → ∃ γ ∈ Ioc (0:ℝ) 1, ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧
      ∀ x ∈ Icc (0:ℝ) γ, ∀ φ : ℝ, |φ| ≤ 1 / T^J → 1 ≤ G T x φ) :
    Estimates e f X := by
  refine ⟨h.continuous,h.zero,h.bound,?_,?_⟩
  · intro he η hη
    obtain ⟨B,hB⟩ := eventually_atTop.1 (hfin he η hη.1)
    obtain ⟨δ,hδ,hs⟩ := h.passage η hη B
    refine ⟨δ,hδ,fun u hu a b ha hab hb hrange => ?_⟩
    obtain ⟨T,C,μ,hT,hC,hμ,s,φ,m,hstart,hend,hr⟩ := hs u hu a b ha hab hb hrange
    exact Decomposition.of_return s φ m (G T) hμ hC hstart hend
      (fun z hz => hB T hT z hz.1) hr
  · intro he
    obtain ⟨γ,hγ,hg⟩ := hinf he
    refine ⟨γ,hγ,fun δ hδ => ?_⟩
    obtain ⟨B,hB⟩ := eventually_atTop.1 (h.launch δ hδ)
    obtain ⟨T,hT,ht⟩ := hg (max B 1)
    have hp : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
    obtain ⟨u,C,μ,hu,hx,hC,hμ,hs⟩ := hB T ((le_max_left _ _).trans hT)
    refine ⟨u,μ,1/T^J,hu,hx,hμ,by positivity,fun hl => ?_⟩
    obtain ⟨R,hstart,hr⟩ := hs hl
    refine Outward.of_return (G T) R (by simpa [f.start] using hx)
      hμ.1 hC ht hstart ?_
    intro n t φ hn hR ht' hz hφ
    exact hr n t φ hn hR ht' ⟨hz.1,hz.2.trans_le hγ.2⟩ hφ

/-- To complete the LS construction, it suffices to realize the clock
law at fixed degree. The finite-row equivalence and both sign tests are
discharged here, before choosing the polynomial family. -/
theorem reduce_to_returns :
    ∃ (m : ℕ) (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ)
      (D J : ℕ), 0 < D ∧ 0 < J ∧
      ∀ (n d : ℕ) (g : ℕ → ℕ), Computable g →
      (∀ e, Poly.Domain n d (g e) ∧
        ∃ f X, ODE.Realizes f (Poly.field n (g e)) ∧ Returns (test P a D e) J f X) →
      PulseConstruction n d := by
  obtain ⟨m,P,a,D,J,hD,hJ,h⟩ := signs
  refine ⟨m,P,a,D,J,hD,hJ,fun n d g hg hreal => ⟨g,hg,fun e => ?_⟩⟩
  obtain ⟨hd,f,X,hr,hret⟩ := hreal e
  exact ⟨hd,f,X,hr,hret.estimates (h e).1 (h e).2⟩

end Stability.Pulses
