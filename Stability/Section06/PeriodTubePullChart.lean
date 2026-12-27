import Stability.Section06.PeriodTubePullLocal
import Stability.Section06.PeriodChartTransport

/-! The polynomial chart supplies both the orientation and the code
invariant. A local deformation of the prefix, after adjoining the
ambient arc, suffices for the conservation argument. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E code Control)
open scoped ContDiff

variable {ι : Box → U} {z : Box} {W : Set Box} {T : Set ℝ} {R : Set E}
    {e : Box → E} {r : ℝ} {G : U → U}

theorem tangent_of_ambient {ψ : U → E} {γ : ℝ → U}
    (hi : DifferentiableAt ℝ ι z) (hinv : (fderiv ℝ ι z).IsInvertible)
    (hd : DifferentiableAt ℝ ψ (ι z))
    (hc : ∀ᶠ u in 𝓝 z, code e u.1 u.2 = ψ (ι u))
    (h₀ : γ 0 = ι z) (hγ : HasDerivAt γ (G (ι z)) 0)
    (hψ : ∀ᶠ t in 𝓝 (0:ℝ), ψ (γ t) = ψ (ι z)) :
    fderiv ℝ (fun u : Box => code e u.1 u.2) z (pull ι G z) = 0 := by
  have he : (fun u : Box => code e u.1 u.2) =ᶠ[𝓝 z] ψ ∘ ι := hc
  rw [he.fderiv_eq,fderiv_comp _ hd hi,ContinuousLinearMap.comp_apply,pull_push hinv]
  have hψ' : DifferentiableAt ℝ ψ (γ 0) := by rwa [h₀]
  have h := hψ'.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [h₀] at h
  exact h.unique ((hasDerivAt_const (0:ℝ) (ψ (ι z))).congr_of_eventuallyEq hψ)

variable {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    (n : Realized d K M L)

theorem conserved_of_reads {B : Set Box} {P : Box → List (Pull.Param ℝ)}
    {a : Actions} {pair : E → ℝ × ℝ} (hinj : Function.Injective pair)
    (hb : B ∈ 𝓝 z) (hm : MapsTo ι B n.V)
    (hr : ∀ u ∈ B, n.Reads a (P u) (ι u) (pair (code e u.1 u.2)))
    (hp : ∀ u ∈ B, ∀ p ∈ P u, p.path)
    (hd : ∀ β : ℝ → Box, β 0 = z → MapsTo β Law.segment B →
      (∀ t ∈ Law.segment, ContDiffAt ℝ 1 β t) →
      (∀ t ∈ Law.segment, ContDiffAt ℝ 1 (ι ∘ β) t) →
      Pull.Param.Deform (P (β 0) ++ [n.trace (ι ∘ β)]) (P (β 1))) :
    Conserved ι (eval n.G) e z := by
  refine ⟨B,hb,fun β c h₀ hβ hβ' hι hγ => ?_⟩
  have h₁ := hβ (right_mem_Icc.mpr zero_le_one)
  exact hinj (n.conserved (γ := ι ∘ β) (fun _ ht => hm (hβ ht)) (fun _ => c) hγ
    (hp _ h₁) (hd β h₀ hβ hβ' hι) (hr _ (hβ (left_mem_Icc.mpr zero_le_one))) (hr _ h₁))

theorem flow_of_realized (hw : IsCompact W) (hi : ∀ z ∈ W, ContDiffAt ℝ 1 ι z)
    (hinv : ∀ z ∈ W, (fderiv ℝ ι z).IsInvertible)
    (ht : Icc (0:ℝ) 1 ⊆ T) (hs : T ×ˢ R ⊆ W)
    (hf : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure R, (ι z,longitudinal ι z) ∈ M)
    (hq : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure R, d.Q (ι z) ≠ 0)
    (hc : Control T R e r) (he : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R, Conserved ι (eval n.G) e z) :
    ∃ b, Flow ι (eval n.G) (pull ι (eval n.G)) T R e b := by
  have hG : ContDiff ℝ 1 (eval n.G) :=
    contDiff_pi.mpr fun i => contDiff_iff_contDiffAt.mpr fun x => read_smooth (n.G i) x
  exact flow_of_conserved hw hi hinv ht hs hG
    (fun z hz => (n.active _ (hf z hz) (hq z hz)).1) hc he

end Stability.Period.Routing.Chart.Tube
