import Stability.Section06.PeriodTubePassage

/-! Pull back the ambient vector field by a tube chart. A positive
longitudinal derivative on the closed ports gives one lower speed
bound for the whole passage. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E code)
open scoped ContDiff

def pull (ι : Box → U) (G : U → U) (z : Box) : Box :=
  (fderiv ℝ ι z).inverse (G (ι z))

def longitudinal (ι : Box → U) (z : Box) : Form :=
  (ContinuousLinearMap.fst ℝ ℝ E).comp (fderiv ℝ ι z).inverse

variable {ι : Box → U} {G : U → U} {z : Box} {W : Set Box}
    {T : Set ℝ} {R : Set E} {e : Box → E}

theorem pull_push (h : (fderiv ℝ ι z).IsInvertible) :
    fderiv ℝ ι z (pull ι G z) = G (ι z) :=
  (h.inverse_apply_eq.mp rfl).symm

theorem pull_continuousAt (hi : ContDiffAt ℝ 1 ι z)
    (hinv : (fderiv ℝ ι z).IsInvertible) (hG : ContinuousAt G (ι z)) :
    ContinuousAt (pull ι G) z :=
  ((hinv.contDiffAt_map_inverse (n := 1)).continuousAt.comp
    (hi.continuousAt_fderiv one_ne_zero)).clm_apply (hG.comp hi.continuousAt)

theorem longitudinal_continuousAt (hi : ContDiffAt ℝ 1 ι z)
    (hinv : (fderiv ℝ ι z).IsInvertible) :
    ContinuousAt (longitudinal ι) z :=
  continuousAt_const.clm_comp ((hinv.contDiffAt_map_inverse (n := 1)).continuousAt.comp
    (hi.continuousAt_fderiv one_ne_zero))

theorem compact_frames (hw : IsCompact W) (hi : ∀ z ∈ W, ContDiffAt ℝ 1 ι z)
    (hinv : ∀ z ∈ W, (fderiv ℝ ι z).IsInvertible) :
    IsCompact ((fun z => (ι z,longitudinal ι z)) '' W) :=
  hw.image_of_continuousOn fun z hz =>
    ContinuousAt.continuousWithinAt ((hi z hz).continuousAt.prodMk_nhds
      (longitudinal_continuousAt (hi z hz) (hinv z hz)))

theorem flow_of_pull (hw : IsCompact W) (hi : ∀ z ∈ W, ContDiffAt ℝ 1 ι z)
    (hinv : ∀ z ∈ W, (fderiv ℝ ι z).IsInvertible)
    (ht : Icc (0:ℝ) 1 ⊆ T) (hs : T ×ˢ R ⊆ W) (hG : Continuous G)
    (hp : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure R, 0 < (pull ι G z).1)
    (htan : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R,
      fderiv ℝ (fun u : Box => code e u.1 u.2) z (pull ι G z) = 0) :
    ∃ b, Flow ι G (pull ι G) T R e b := by
  have hs' : Icc (0:ℝ) 1 ×ˢ R ⊆ W := fun _ hz => hs ⟨ht hz.1,hz.2⟩
  have hcl : Icc (0:ℝ) 1 ×ˢ closure R ⊆ W := by
    simpa only [closure_prod_eq,isClosed_Icc.closure_eq] using closure_minimal hs' hw.isClosed
  have hc : ContinuousOn (pull ι G) W := fun z hz =>
    (pull_continuousAt (hi z hz) (hinv z hz) hG.continuousAt).continuousWithinAt
  have hk := hw.of_isClosed_subset (isClosed_Icc.prod isClosed_closure) hcl
  obtain ⟨b,hb,hle⟩ := hk.exists_forall_le' ((hc.mono hcl).fst) hp
  exact ⟨b,ht,hc.mono hs,hb,fun z hz => hle z ⟨hz.1,subset_closure hz.2⟩,htan,
    fun z hz => (hi z (hs' hz)).differentiableAt one_ne_zero,
    fun z hz => pull_push (hinv z (hs' hz))⟩

end Stability.Period.Routing.Chart.Tube
