import Stability.Section06.PeriodSegmentMotionSmooth

/-! Construct the local motion on one loop or on a constant section.
A single clock describes the nominal chart and its response. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Topology Set Pull Routing.Cross
open Stability.Period.Section (E)
open scoped ContDiff

variable {ι : Box → U} {p : U → Z} {z : Box} {A : Box → E ≃ ℝ × ℝ}
    {q : Param ℝ} {τ : Box → ℝ} {x y : ℝ}

namespace Motion

@[simp] theorem chart_coords (q : ℝ → Z) : chart (coords q) = q := by
  funext t i
  cases i <;> rfl

theorem chart_smooth (hq : q.path) {t : ℝ} (ht : t ∈ Picard.I) :
    ContDiffAt ℝ 1 (chart q) t := by
  apply contDiffAt_pi.mpr
  intro i
  have h := hq _ ht
  cases i
  · exact h.u
  · exact h.r
  · exact h.R
  · exact h.y
  · exact h.Y
  · exact h.V

theorem constant_path {w : Z} (hc : OnCurves w) (hs : w ∈ Surface) :
    (coords (fun _ : ℝ => w)).path := fun _ _ =>
  (coords_valid contDiffAt_const hc hs).weaken (by norm_num)

def loop (s : System x y) (i : Loop) := chart (s.paths i)

def step (s : System x y) (i : Loop) (B : E ≃ ℝ × ℝ) := response (s.based i).path B

@[simp] theorem step_zero (s : System x y) (i : Loop) (B : E ≃ ℝ × ℝ) :
    step s i B 0 = B := response_start _ _

@[simp] theorem step_one (s : System x y) (i : Loop) (B : E ≃ ℝ × ℝ) (a : E) :
    step s i B 1 a = s.actions.step (B a) i :=
  (s.realizes i _ _).mp (finish (s.based i).path (B a))

end Motion

theorem LocalMotion.piece (hq : q.path) (B : E ≃ ℝ × ℝ) (hτ : ContDiffAt ℝ 1 τ z)
    (h : ∀ᶠ u in 𝓝 z, τ u ∈ Picard.I ∧ p (ι u) = Motion.chart q (τ u) ∧
      A u = Motion.response hq B (τ u)) :
    LocalMotion ι p (fun w => A w) z := by
  choose v hv hs he using fun a : E => Motion.solves hq (B a)
  refine ⟨τ,Motion.chart q,fun t a => v a t,hq,?_,hs,?_⟩
  · intro a b hab
    exact B.injective ((hv a).symm.trans (hab.trans (hv b)))
  filter_upwards [hτ.eventually (by simp),h] with u hu hu'
  refine ⟨hu,hu'.1,hu'.2.1,?_⟩
  rw [hu'.2.2]
  funext a
  exact (he a _ hu'.1).symm

theorem LocalMotion.constant {w : Z} (hc : OnCurves w) (hs : w ∈ Surface)
    (B : E ≃ ℝ × ℝ) (h : ∀ᶠ u in 𝓝 z, p (ι u) = w ∧ A u = B) :
    LocalMotion ι p (fun u => A u) z := by
  apply LocalMotion.piece (Motion.constant_path hc hs) B (τ := fun _ => 0) contDiffAt_const
  filter_upwards [h] with u hu
  exact ⟨left_mem_Icc.mpr zero_le_one,by rw [Motion.chart_coords]; exact hu.1,
    by rw [Motion.response_start]; exact hu.2⟩

theorem LocalMotion.loop (s : System x y) (i : Loop) (B : E ≃ ℝ × ℝ)
    (hτ : ContDiffAt ℝ 1 τ z)
    (h : ∀ᶠ u in 𝓝 z, τ u ∈ Picard.I ∧ p (ι u) = Motion.loop s i (τ u) ∧
      A u = Motion.step s i B (τ u)) :
    LocalMotion ι p (fun w => A w) z :=
  LocalMotion.piece (s.based i).path B hτ h

namespace Motion

/-- A local prescription uses a fixed change of coordinates on the
incoming pair, followed by transport along one prescribed path. -/
def Patch (ι : Box → U) (p : U → Z) (A : Box → E ≃ ℝ × ℝ) (z : Box) : Prop :=
  ∃ (q : Param ℝ) (hq : q.path) (B : E ≃ ℝ × ℝ) (τ : Box → ℝ),
    ContDiff ℝ 1 B ∧ ContDiff ℝ 1 B.symm ∧ ContDiffAt ℝ 1 τ z ∧
    ∀ᶠ u in 𝓝 z, τ u ∈ Picard.I ∧ p (ι u) = chart q (τ u) ∧
      A u = response hq B (τ u)

theorem Patch.constant {w : Z} (hc : OnCurves w) (hs : w ∈ Surface)
    (B : E ≃ ℝ × ℝ) (hb : ContDiff ℝ 1 B) (hi : ContDiff ℝ 1 B.symm)
    (h : ∀ᶠ u in 𝓝 z, p (ι u) = w ∧ A u = B) : Patch ι p A z := by
  refine ⟨_,constant_path hc hs,B,fun _ => 0,hb,hi,contDiffAt_const,?_⟩
  filter_upwards [h] with u hu
  exact ⟨left_mem_Icc.mpr zero_le_one,by rw [chart_coords]; exact hu.1,
    by rw [response_start]; exact hu.2⟩

theorem Patch.loop (s : System x y) (i : Loop) (B : E ≃ ℝ × ℝ)
    (hb : ContDiff ℝ 1 B) (hi : ContDiff ℝ 1 B.symm) (hτ : ContDiffAt ℝ 1 τ z)
    (h : ∀ᶠ u in 𝓝 z, τ u ∈ Picard.I ∧ p (ι u) = Motion.loop s i (τ u) ∧
      A u = step s i B (τ u)) : Patch ι p A z :=
  ⟨_,(s.based i).path,B,τ,hb,hi,hτ,h⟩

theorem Patch.motion (h : Patch ι p A z) : LocalMotion ι p (fun w => A w) z := by
  obtain ⟨_,hq,B,_,_,_,hτ,he⟩ := h
  exact LocalMotion.piece hq B hτ he

theorem Patch.smooth (h : Patch ι p A z) (a : E) :
    ContDiffAt ℝ 1 (fun w : Box × E => A w.1 w.2) (z,a) := by
  obtain ⟨_,hq,_,τ,hb,_,hτ,he⟩ := h
  have h' := (continuousAt_fst (p := (z,a))).eventually he
  refine (response_smooth hq hb (hτ.comp (z,a) contDiffAt_fst)
    (h'.mono fun _ hu => hu.1) contDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [h'] with w hw
  rw [hw.2.2]
  rfl

theorem Patch.inverse (h : Patch ι p A z) (v : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun w : Box × ℝ × ℝ => (A w.1).symm w.2) (z,v) := by
  obtain ⟨_,hq,_,τ,_,hi,hτ,he⟩ := h
  have h' := (continuousAt_fst (p := (z,v))).eventually he
  refine (inverse_smooth hq hi (hτ.comp (z,v) contDiffAt_fst)
    (h'.mono fun _ hu => hu.1) contDiffAt_snd).congr_of_eventuallyEq ?_
  filter_upwards [h'] with w hw
  rw [hw.2.2]
  rfl

end Motion
end Stability.Period.Routing.Chart.Tube
