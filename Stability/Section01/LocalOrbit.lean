import Stability.Section01.LocalFamily
import Stability.Section07.Forward

/-! The formulation with arbitrary bounded sets agrees with the ball
bounds used by the padding and Taylor compilers. -/
noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power Scalar Rates Gaussian Set

variable {n d k : ℕ}

def OrbitBound (F : Space n → Space n) : Prop :=
  (∀ x, ∃ γ, ODE.Solves F x γ) ∧
    ∀ S : Set (Space n), Bornology.IsBounded S →
      Bornology.IsBounded {y | ∃ x ∈ S, ∃ γ, ODE.Solves F x γ ∧
        ∃ t : ℝ, 0 ≤ t ∧ γ t = y}

theorem radius_bound {S : Set (Space n)} (h : Bornology.IsBounded S) :
    ∃ R : ℝ, ∀ x ∈ S, radius x ≤ R := by
  have hc := (Metric.isCompact_of_isClosed_isBounded isClosed_closure h.closure).image
    Radial.radius_cont
  obtain ⟨R,hR⟩ := hc.bddAbove
  exact ⟨R,fun x hx => hR (mem_image_of_mem _ (subset_closure hx))⟩

theorem orbit_bound_iff (F : Space n → Space n) : OrbitBound F ↔ BoundedImages F := by
  constructor
  · rintro ⟨hs,hb⟩ R
    have hr : Bornology.IsBounded {x : Space n | radius x ≤ R} :=
      isBounded_iff_forall_norm_le.mpr ⟨R,fun x hx => (Radial.norm_le_radius x).trans hx⟩
    obtain ⟨B,hB⟩ := radius_bound (hb _ hr)
    exact ⟨B,fun x hx => ⟨hs x,fun γ hγ t ht => hB _ ⟨x,hx,γ,hγ,t,ht,rfl⟩⟩⟩
  intro h
  constructor
  · intro x
    obtain ⟨_,hb⟩ := h (radius x)
    exact (hb x le_rfl).1
  intro S hs
  obtain ⟨R,hR⟩ := radius_bound hs
  obtain ⟨B,hB⟩ := h R
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨B,?_⟩
  rintro _ ⟨x,hx,γ,hγ,t,ht,rfl⟩
  exact (Radial.norm_le_radius _).trans ((hB x (hR _ hx)).2 γ hγ t ht)

/-- A single reduction gives exact degree, a vanishing jet and both
dynamical promises in the bounded-set formulation. -/
theorem LocalFamily.orbits (h : LocalFamily n d k) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
      ZeroJet k (Poly.field n (g e)) ∧ OrbitBound (Poly.field n (g e)) ∧
      (ODE.LS (Poly.field n (g e)) ↔ FiniteRows e) := by
  obtain ⟨g,hg,ha⟩ := h
  exact ⟨g,hg,fun e => ⟨(ha e).1.1,(ha e).1.2.1,
    (orbit_bound_iff _).mpr (ha e).1.2.2,(ha e).2⟩⟩

/-- The Gaussian vector fields are globally bounded as well as globally
Lipschitz. Their forward orbits have a uniform bound on each bounded
set of initial states. -/
def ControlledInput (n k i : ℕ) :=
  ∃ F : Space n → Space n, Accepts i F ∧ ¬ PolynomialField F ∧ Controlled F ∧
    ZeroJet k F ∧ OrbitBound F

theorem LocalFamily.controlled (h : LocalFamily n d k) :
    CompleteOn PiThree (ControlledInput n k) (Taylor.Holds (n := n) ODE.LS) := by
  obtain ⟨U,hU,hu⟩ := (Taylor.upper n).1
  refine ⟨⟨U,hU,fun i ⟨F,hF,_⟩ => hu i ⟨F,hF⟩⟩,fun Q hQ => ?_⟩
  obtain ⟨g,hg,hr⟩ := h.polynomial.2 Q hQ
  obtain ⟨f,hf,ht⟩ := Gaussian.transfer n
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨⟨hd,hj,hb⟩,he⟩ := hr e
  have h' := ht _ _ hd
  exact ⟨⟨_,h'.accepts,h'.nonpoly,h'.control,h'.jet k hj,
    (orbit_bound_iff _).mpr (h'.images hb)⟩,
    he.trans (h'.ls.symm.trans (Taylor.holds_iff h'.accepts ODE.LS).symm)⟩

end Stability.PowerPadding
