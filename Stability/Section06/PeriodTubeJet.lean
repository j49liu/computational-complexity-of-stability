import Stability.Section06.PeriodTransit
import Stability.Section06.PeriodChartContinuity

/-! # Differentiating the transverse error in a tube

The decoder includes the fixed prefix and the short connector. Its
first argument gives the position in tube coordinates. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E Control)
open scoped ContDiff

abbrev Box := ℝ × E
abbrev Data := Box × Z × ℝ × ℝ
abbrev Source := Box × State

def input (x : Source) : Data := (x.1,x.2.1.1,x.2.2.1.1,x.2.2.2.1)

def center (ι : Box → U) (p : U → Z) (X Y : U → ℝ) (x : Box) : Source :=
  (x,state p X Y (ι x))

def error (ι : Box → U) (D : Data → E) (p : U → Z) (X Y : U → ℝ) (x : Box) :=
  D (input (center ι p X Y x))

def column (ι : Box → U) (x : Source) : E →L[ℝ] Data :=
  ((ContinuousLinearMap.id ℝ Box).prod
    ((x.2.1.2.prod (x.2.2.1.2.prod x.2.2.2.2)).comp (fderiv ℝ ι x.1))).comp
      (ContinuousLinearMap.inr ℝ ℝ E)

def sample (ι : Box → U) (D : Data → E) (x : Source) : E × (E →L[ℝ] E) :=
  (D (input x),(fderiv ℝ D (input x)).comp (column ι x))

variable {ι : Box → U} {D : Data → E} {p : U → Z} {X Y : U → ℝ} {x : Box}

theorem derivative (hi : ContDiffAt ℝ 1 ι x) (hp : ContDiffAt ℝ 1 p (ι x))
    (hx : ContDiffAt ℝ 1 X (ι x)) (hy : ContDiffAt ℝ 1 Y (ι x))
    (hd : ContDiffAt ℝ 1 D (input (center ι p X Y x))) :
    ContDiffAt ℝ 1 (error ι D p X Y) x ∧
      sample ι D (center ι p X Y x) =
        (error ι D p X Y x,fderiv ℝ (fun z => error ι D p X Y (x.1,z)) x.2) := by
  have hs := hp.prodMk (hx.prodMk hy)
  have hs' := contDiffAt_id.prodMk (hs.comp x hi)
  have h := (hp.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    ((hx.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hy.differentiableAt one_ne_zero).hasFDerivAt)
  have h' := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (h.comp x (hi.differentiableAt one_ne_zero).hasFDerivAt)
  have h₁ : HasFDerivAt (fun z : E => (x.1,z)) (ContinuousLinearMap.inr ℝ ℝ E) x.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id _)
  refine ⟨hd.comp x hs',Prod.ext rfl ?_⟩
  exact ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp x.2 (h'.comp _ h₁)).fderiv.symm

private theorem pair {M N L : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {f : Source → M →L[ℝ] N} {g : Source → M →L[ℝ] L} {z : Source}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) :
    ContinuousAt (fun t => (f t).prod (g t)) z :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (hf.prodMk_nhds hg)

theorem input_cont : Continuous input := by unfold input; fun_prop

theorem sample_cont {z : Source} (hi : ContDiffAt ℝ 1 ι z.1)
    (hd : ContDiffAt ℝ 1 D (input z)) : ContinuousAt (sample ι D) z := by
  have hc : ContinuousAt (fun w : Source => w.2.1.2.prod (w.2.2.1.2.prod w.2.2.2.2)) z := by
    apply pair
    · fun_prop
    apply pair <;> fun_prop
  have hf := (hi.continuousAt_fderiv one_ne_zero).comp (x := z) (f := Prod.fst) continuousAt_fst
  have hcol : ContinuousAt (column ι) z :=
    (pair continuousAt_const (hc.clm_comp hf)).clm_comp continuousAt_const
  exact (hd.continuousAt.comp input_cont.continuousAt).prodMk_nhds
    (((hd.continuousAt_fderiv one_ne_zero).comp input_cont.continuousAt).clm_comp hcol)

end Stability.Period.Routing.Chart.Tube
