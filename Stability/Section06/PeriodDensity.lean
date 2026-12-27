import Stability.Section06.PeriodInverse

/-! # Reduction to unconstrained approximation of free coordinates

The geometric hypotheses are given on an open neighborhood. Equality
of the reconstructed data off the cuts extends by continuity, hence
also as equality of first derivatives. No approximation or closeness
assumption is made on any quotient with a vanishing denominator. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology

variable {ι : Type} [Fintype ι] {x : Point ι}

theorem both_smooth {a b f g : Point ι → ℝ} (ha : ContDiffAt ℝ 1 a x)
    (hb : ContDiffAt ℝ 1 b x) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hn : Sep (a x) (b x)) :
    ContDiffAt ℝ 1 (fun w => both (a w) (b w) (f w) (g w)) x :=
  ((ha.mul hg).add (hb.mul hf)).div ((ha.pow 2).add (hb.pow 2)) hn.ne'

structure SmoothFactors (s : Point ι → Factors) (x : Point ι) : Prop where
  data : ∀ i, ContDiffAt ℝ 1 (fun w => (s w).d i) x
  second : ContDiffAt ℝ 1 (fun w => (s w).qFactor) x
  split : ContDiffAt ℝ 1 (fun w => (s w).lFactor) x
  pos : ContDiffAt ℝ 1 (fun w => (s w).posRatio) x
  neg : ContDiffAt ℝ 1 (fun w => (s w).negRatio) x
  fp : ContDiffAt ℝ 1 (fun w => (s w).firstPos) x
  fm : ContDiffAt ℝ 1 (fun w => (s w).firstNeg) x
  gp : ContDiffAt ℝ 1 (fun w => (s w).secondPos) x
  gm : ContDiffAt ℝ 1 (fun w => (s w).secondNeg) x

variable {s : Point ι → Factors}

def free (s : Point ι → Factors) (w : Point ι) := (s w).encode

theorem SmoothFactors.smooth {p : Point Output} (h : SmoothFactors s x)
    (hv : (s x).Valid p) : ContDiffAt ℝ 1 (free s) x := by
  have ha : ContDiffAt ℝ 1 (fun w => plus (s w).d) x :=
    ((h.data .hp).pow 2).sub contDiffAt_const
  have hb : ContDiffAt ℝ 1 (fun w => minus (s w).d) x :=
    ((h.data .hm).pow 2).sub contDiffAt_const
  have hf : ContDiffAt ℝ 1 (fun w => F (s w).d) x := (h.data .rp).mul (h.data .rm)
  have hg : ContDiffAt ℝ 1 (fun w => G (s w).d) x := (h.data .qp).mul (h.data .qm)
  have hc : ContDiffAt ℝ 1 (fun w => cut (s w).d) x := ha.mul hb
  have h₁ := both_smooth ((h.data .rp).pow 2) ((h.data .rm).pow 2) h.fp h.fm hv.hF
  have h₂ := both_smooth ((h.data .qp).pow 2) ((h.data .qm).pow 2) h.gp h.gm hv.hG
  have h₃ := both_smooth (hf.pow 2) (hg.pow 2) h₁ h₂ hv.coords
  have hj := both_smooth ((hf.pow 2).mul (hg.pow 2)) hc h₃ h.split hv.separated
  have hB := both_smooth hc hg (both_smooth ha hb h.pos h.neg hv.ratio) h.second hv.ratiosG
  apply contDiffAt_pi.mpr
  intro i
  cases i
  · exact h.data .rp
  · exact h.data .rm
  · exact h.data .qp
  · exact h.data .qm
  · exact h.data .hp
  · exact h.data .hm
  · exact h.data .H
  · exact hB
  · exact hj
  · exact h.data .u

variable {S K : Set (Point ι)} {p : Point ι → Point Output}

def offCuts (p : Point ι → Point Output) (S : Set (Point ι)) :=
  {w ∈ S | p w .radius₁ ≠ 0 ∧ p w .radius₂ ≠ 0 ∧ Factors.split (p w) ≠ 0}

structure Presentation (S : Set (Point ι)) (p : Point ι → Point Output)
    (s : Point ι → Factors) : Prop where
  opened : IsOpen S
  cont : ∀ w ∈ S, ContinuousAt p w
  curves : ∀ w ∈ S, OnCurves (p w)
  smooth : ∀ w ∈ S, SmoothFactors s w
  inputs : ∀ w ∈ S, (s w).Valid (p w)
  dense : S ⊆ closure (offCuts p S)

theorem Presentation.agrees (h : Presentation S p s) (hx : x ∈ S) :
    reconstruct (free s x) = p x := by
  have hi := h.inputs x hx
  have he := (reconstruct_smooth hi.admissible).continuousAt.comp
    (f := free s) (x := x) ((h.smooth x hx).smooth hi).continuousAt
  have := mem_closure_iff_nhdsWithin_neBot.mp (h.dense hx)
  apply tendsto_nhds_unique_of_eventuallyEq
    (he.tendsto.mono_left (nhdsWithin_le_nhds (s := offCuts p S))) (h.cont x hx).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (h.inputs w hw.1).recover (h.curves w hw.1) hw.2.1 hw.2.2.1 hw.2.2.2

theorem Presentation.jet_eq (h : Presentation S p s) (hx : x ∈ S) :
    jet (reconstruct ∘ free s) x = jet p x := by
  have he : reconstruct ∘ free s =ᶠ[𝓝 x] p :=
    (h.opened.eventually_mem hx).mono fun _ hw => h.agrees hw
  exact Prod.ext he.self_of_nhds he.fderiv_eq

def polyData (P : Coord → MvPolynomial ι ℚ) (x : Point ι) (i : Coord) := read (P i) x

/-- Any sufficiently close polynomial approximations to the ten free
coordinates yield rational approximations with the two curve identities
on an open neighborhood of the compact set. The plane coordinate is
copied unchanged, so every imposed zero is retained. -/
theorem Presentation.approximation (h : Presentation S p s) (hk : IsCompact K)
    (hs : K ⊆ S) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ P : Coord → MvPolynomial ι ℚ, Close K δ (free s) (polyData P) →
      ∃ q : Point ι → Point Output, (∀ i, Regular K (fun x => q x i)) ∧
        (∀ x, q x .angle = read (P .u) x) ∧
        (∃ V : Set (Point ι), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, OnCurves (q x)) ∧
        Close K ε p q := by
  obtain ⟨δ,hδ,hh⟩ := uniform_reconstruction (f := free s) hk
    (fun w hw => (h.inputs w (hs hw)).admissible)
    (fun w hw => (h.smooth w (hs hw)).smooth (h.inputs w (hs hw))) he
  refine ⟨δ,hδ,?_⟩
  intro P hp
  obtain ⟨hr,ho,hc⟩ := hh (polyData P) (fun i => Regular.poly (P i)) hp
  let q := reconstruct ∘ polyData P
  refine ⟨q,hr,fun _ => rfl,⟨interior {w | OnCurves (q w)},isOpen_interior,?_,?_⟩,?_⟩
  · exact fun w hw => mem_interior_iff_mem_nhds.mpr ((ho w hw).mono fun _ hi => hi.2)
  · intro w hw
    change w ∈ {w | OnCurves (q w)}
    exact interior_subset hw
  intro w hw
  rw [← h.jet_eq (hs hw)]
  exact hc w hw

end Stability.Period.Routing
