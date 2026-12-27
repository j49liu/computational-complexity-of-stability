import Stability.Section06.PeriodChartUndoIntegral
import Stability.Section06.PeriodChartTracking

/-! # Regularity of the inverse connector

Pull back the connection on the joint space of endpoints and time.
Its time component is C¹ and vanishes on the diagonal. Thus the
fundamental matrix is C¹ in both endpoints near a constant segment.
The determinant-one identity gives a polynomial formula for undoing
the transport in response coordinates. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Filter Topology Picard Pull
open scoped Matrix.Norms.Operator

namespace Undo

def segment (z : (Z × Z) × ℝ) := line z.1.1 z.1.2 z.2

def parameters := coords (restore ∘ segment)

def coefficient (z : (Z × Z) × ℝ) :=
  mat ((short z.1.1 z.1.2).law 1 z.2)

theorem opened : IsOpen (segment ⁻¹' Domain) :=
  domain_open.preimage (by unfold segment line; fun_prop)

theorem valid (x) (hx : x ∈ segment ⁻¹' Domain) : parameters.Valid 2 x :=
  coords_valid ((restore_smooth hx).comp x (f:=segment) (by unfold segment line; fun_prop))
    (restore_curves hx) hx.1

theorem coefficient_eq (x) (hx : x ∈ segment ⁻¹' Domain) :
    coefficient x = parameters.form (0,1) x := by
  have hp : HasDerivAt (fun t => (x.1,t)) (0,1) x.2 :=
    (hasDerivAt_const _ x.1).prodMk (hasDerivAt_id' x.2)
  have he : short x.1.1 x.1.2 = parameters.comp (fun t => (x.1,t)) := rfl
  have hl := Param.law_comp (F:=parameters) (p:=fun t => (x.1,t)) (t:=x.2)
    ((valid x hx).weaken (by norm_num)) hp
  rw [coefficient,he,hl]
  rfl

theorem coefficient_smooth (x) (hx : x ∈ segment ⁻¹' Domain) :
    ContDiffAt ℝ 1 coefficient x := by
  apply (Param.smooth opened.uniqueDiffOn valid hx (0,1)).mat.congr_of_eventuallyEq
  filter_upwards [opened.mem_nhds hx] with y hy
  exact coefficient_eq y hy

variable {z : Z}

theorem constant (z : Z) (t : ℝ) : line z z t = z := by
  rw [line,← add_smul,sub_add_cancel,one_smul]

theorem fits (hz : z ∈ Domain) : Fits z z := by
  intro t _
  rwa [constant]

theorem fits_near (hz : z ∈ Domain) :
    ∀ᶠ y : Z × Z in 𝓝 (z,z), Fits y.1 y.2 :=
  tube (x:=(z,z)) (P:=fun y t => (y,t) ∈ segment ⁻¹' Domain)
    fun t ht => opened.mem_nhds (show ((z,z),t) ∈ segment ⁻¹' Domain from fits hz t ht)

theorem diagonal (hz : z ∈ Domain) (t) (ht : t ∈ I) :
    coefficient ((z,z),t) = 0 := by
  have hs : Param.Still (short z z) := by
    intro s _
    simp [short,coords,constant]
  exact hs.zero (fits hz).path ht

def matrix (y : Z × Z) := transport ((short y.1 y.2).law 1)

theorem matrix_smooth (hz : z ∈ Domain) : ContDiffAt ℝ 1 matrix (z,z) := by
  have ha : Good coefficient (z,z) := fun t ht => coefficient_smooth _ (fits hz t ht)
  refine endpoint (V:=fun y => fundamental (fun t => coefficient (y,t))) ha (diagonal hz) ?_
  filter_upwards [ha.near] with y hy
  exact fundamental_solves hy.cont

theorem entry_smooth (hz : z ∈ Domain) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun y => matrix y i j) (z,z) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _
    (matrix_smooth hz)

def reverse (M : Mat) (u : ℝ × ℝ) : ℝ × ℝ :=
  (M 1 1 * (u.1-M 0 2) - M 0 1 * (u.2-M 1 2),
    M 0 0 * (u.2-M 1 2) - M 1 0 * (u.1-M 0 2))

theorem reverse_eq {M : Mat} {B : Arrow}
    (h : ∀ v, column (B.act v) = M.mulVec (column v)) (u : ℝ × ℝ) :
    B.undo u = reverse M u := by
  have h₀ := congrFun (h (0,0)) 0
  have h₁ := congrFun (h (0,0)) 1
  have h₂ := congrFun (h (1,0)) 0
  have h₃ := congrFun (h (1,0)) 1
  have h₄ := congrFun (h (0,1)) 0
  have h₅ := congrFun (h (0,1)) 1
  simp [column,Arrow.act,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅
  have ha : B.a = M 0 0 := by linarith
  have hb : B.b = M 0 1 := by linarith
  have hc : B.c = M 1 0 := by linarith
  have hd : B.d = M 1 1 := by linarith
  rw [Arrow.undo,ha,hb,hc,hd,h₀,h₁]
  rfl

theorem undo_eq {w : Z} (h : Fits z w) (u : ℝ × ℝ) :
    undo z w u = reverse (matrix (z,w)) u := by
  have hr := Param.regular h.path
  simp only [undo,h,↓reduceDIte]
  apply reverse_eq
  intro v
  exact (carries hr _ _).mp ((hr.affine.choose_spec _ _).mpr rfl)

end Undo

theorem undo_smooth {z : Z} (hz : z ∈ Domain) (u : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun w : Z × Z × ℝ × ℝ => undo w.1 w.2.1 w.2.2) (z,z,u) := by
  let g := fun w : Z × Z × ℝ × ℝ => (w.1,w.2.1)
  have hg : ContDiffAt ℝ 1 g (z,z,u) := by unfold g; fun_prop
  have hm (i j : Fin 3) : ContDiffAt ℝ 1 (fun w => Undo.matrix (g w) i j) (z,z,u) :=
    (Undo.entry_smooth hz i j).comp (f:=g) (g:=fun y => Undo.matrix y i j) (z,z,u) hg
  have hs : ContDiffAt ℝ 1 (fun w => Undo.reverse (Undo.matrix (g w)) w.2.2) (z,z,u) := by
    have h₁ : ContDiffAt ℝ 1 (fun w : Z × Z × ℝ × ℝ => w.2.2.1) (z,z,u) := by fun_prop
    have h₂ : ContDiffAt ℝ 1 (fun w : Z × Z × ℝ × ℝ => w.2.2.2) (z,z,u) := by fun_prop
    have hx := h₁.sub (hm 0 2)
    have hy := h₂.sub (hm 1 2)
    exact (((hm 1 1).mul hx).sub ((hm 0 1).mul hy)).prodMk
      (((hm 0 0).mul hy).sub ((hm 1 0).mul hx))
  apply hs.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually (Undo.fits_near hz)] with w hw
  exact Undo.undo_eq hw _

end Stability.Period.Routing.Chart
