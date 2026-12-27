import Stability.Section06.PeriodCOne
import Stability.Section06.PeriodPresentation
import Stability.Section06.PeriodParity
import Stability.Section06.PeriodOpen

/-! # Lemma 6.1

The source hypotheses concern the smooth paths and their six lists
of transverse crossings. The approximant has one rational denominator
for every component, nonzero on a neighborhood of the entire compact
set. It remains in the open part of the two-curve surface. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S K : Set (Point ι)} {p : Point ι → Point Output}

def EvenPair (S : Set (Point ι)) (f b : Point ι → ℝ) : Prop :=
  Parity S f b ∧ Parity S f (fun w => -b w)

omit [Fintype ι] in
theorem EvenPair.sides {f b : Point ι → ℝ} (h : EvenPair S f b) :
    BothSides S f b := ⟨h.1.side,h.2.side⟩

structure Paths (S : Set (Point ι)) (p : Point ι → Point Output) : Prop
    extends Transverse S p where
  surface : ∀ x ∈ S, p x ∈ Surface
  r : EvenPair S (fun x => p x .radius₁) (fun x => p x .ordinate₁)
  q : EvenPair S (fun x => p x .radius₂) (fun x => p x .ordinate₂)
  split : EvenPair S (fun x => Factors.split (p x)) (fun x => p x .radius₁ * p x .radius₂)

theorem rational_paths (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (L : MvPolynomial ι ℚ)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q : Point ι → Point Output) (D : MvPolynomial ι ℚ)
      (P : Output → MvPolynomial ι ℚ) (V : Set (Point ι)),
      IsOpen V ∧ K ⊆ V ∧ Close K ε p q ∧
      (∀ x, read L x = 0 → q x .angle = 0) ∧
      ∀ x ∈ V, OnCurves (q x) ∧ q x ∈ Surface ∧ read D x ≠ 0 ∧
        ∀ i, q x i * read D x = read (P i) x := by
  have hc : Crossings S p := ⟨h.toTransverse,h.r.sides,h.q.sides,h.split.sides⟩
  obtain ⟨s,hp⟩ := hc.presentation
  obtain ⟨δ,hδ,ht⟩ := near_target hk (fun x hx => hp.cont x (hs hx))
    surface_open (fun x hx => h.surface x (hs hx))
  obtain ⟨q,hq,h₀,⟨U,hU,hKU,hc⟩,hb⟩ := hp.rational_paths hk hs (dense hk) L hz (lt_min he hδ)
  obtain ⟨V,hV,hKV,hv⟩ := ht q hq (fun x hx => (lt_min_iff.mp (hb x hx)).2)
  obtain ⟨D,P,W,hW,hKW,hw⟩ := common_denominator hq
  refine ⟨q,D,P,U ∩ V ∩ W,(hU.inter hV).inter hW,fun x hx =>
    ⟨⟨hKU hx,hKV hx⟩,hKW hx⟩,fun x hx => (lt_min_iff.mp (hb x hx)).1,h₀,?_⟩
  exact fun x hx => ⟨hc x hx.1.1,hv x hx.1.2,hw x hx.2⟩

end Stability.Period.Routing
