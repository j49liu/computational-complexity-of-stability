import Stability.Section06.PeriodTubeRoute
import Stability.Section06.PeriodTubeFrameStraight

/-! # Routing any finite assignment between two horizontal planes

Finitely many distinct centers on the top face can be matched to
arbitrary distinct centers on the bottom face. The thin connecting
tubes avoid a prescribed slab and have straight vertical collars with
the requested oriented transverse frames. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Bend
open Filter Set Topology Real
open Stability.Period.Routing.Cross (U)
open Stability.Period.Section (E)
open scoped ContDiff

open Stability.Period.Routing.Chart.Tube (Box)

def slab (M : ℝ) := {u : U | u 0 ≤ M ∧ |u 2| ≤ 1/2}

theorem slab_closed (M : ℝ) : IsClosed (slab M) :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_le (continuous_apply 2).abs continuous_const)

variable {ι : Type*} {f g : ι → E} {M : ℝ}

namespace Route
variable (r : Route f g M) (i : ι)

def arc (t : ℝ) := r.path i (12*t)

theorem smooth_arc (t : ℝ) : ContDiffAt ℝ ∞ (r.arc i) t :=
  (r.local_path i (12*t)).1.comp (f := fun s => 12*s) t (by fun_prop)

theorem regular_arc (t : ℝ) : deriv (r.arc i) t ≠ 0 := by
  have hd := (r.local_path i (12*t)).1.differentiableAt (by simp)
  have h := hd.hasDerivAt.scomp t ((hasDerivAt_id' t).const_mul 12)
  change deriv (r.path i ∘ fun s => 12*s) t ≠ 0
  rw [h.deriv]
  exact smul_ne_zero (by norm_num) (r.local_path i _).2

theorem time_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 12*t ∈ Icc (0:ℝ) 12 :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem injective : InjOn (r.arc i) (Icc (0:ℝ) 1) := by
  intro s hs t ht he
  exact mul_left_cancel₀ (by norm_num : (12:ℝ) ≠ 0)
    (r.unique_path (i := i) (j := i) (time_mem hs) (time_mem ht) he).2

theorem disjoint : Pairwise fun i j => Disjoint (r.arc i '' Icc (0:ℝ) 1)
    (r.arc j '' Icc (0:ℝ) 1) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact hij (r.unique_path (i := i) (j := j) (time_mem hs) (time_mem ht) he.symm).1

theorem avoids : Disjoint (r.arc i '' Icc (0:ℝ) 1) (slab M) := by
  rw [disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ ⟨hx,hz⟩
  unfold arc at hx hz
  rcases le_or_gt (12*t) 5 with h|h
  · linarith [r.above i ⟨(time_mem ht).1,h⟩,le_abs_self (r.path i (12*t) 2)]
  rcases le_or_gt 7 (12*t) with k|k
  · linarith [r.below i ⟨k,(time_mem ht).2⟩,neg_le_abs (r.path i (12*t) 2)]
  exact (r.middle i ⟨h,k⟩).2.not_ge hx

variable {c : LinearCollar}

theorem collar_start (hp : c.point = ![f i 0,f i 1,1]) (hu : c.tangent = ![0,0,12]) :
    r.arc i =ᶠ[𝓝 0] c.line 0 := by
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/48)] with t ht
  rw [arc,r.upper i (by linarith : 12*t ≤ 5),turn,shift_zero (by linarith),
    level_early (by linarith),LinearCollar.line,hp,hu]
  funext k
  fin_cases k <;> simp
  ring

theorem collar_end (hp : c.point = ![g i 0,g i 1,-1]) (hu : c.tangent = ![0,0,12]) :
    r.arc i =ᶠ[𝓝 1] c.line 1 := by
  filter_upwards [lt_mem_nhds (by norm_num : (47:ℝ)/48 < 1)] with t ht
  rw [arc,r.lower i (by linarith : 7 ≤ 12*t),turn,shift_zero (by linarith),
    level_early (by linarith),LinearCollar.line,hp,hu]
  funext k
  fin_cases k <;> simp
  ring

end Route

theorem vertical_tubes [Finite ι] (hf : Function.Injective f) (hg : Function.Injective g)
    (M : ℝ) (left right : ι → LinearCollar)
    (h₀ : ∀ i, (left i).point = ![f i 0,f i 1,1] ∧ (left i).tangent = ![0,0,12])
    (h₁ : ∀ i, (right i).point = ![g i 0,g i 1,-1] ∧ (right i).tangent = ![0,0,12]) :
    ∃ (φ : ι → Box → U) (ε δ : ℝ), 0 < δ ∧ δ < ε ∧ δ < 1/2 ∧
      (∀ i, ∀ t ∈ Icc (-δ) δ, ∀ x : E, φ i (t,x) = (left i).embed 0 (t,x)) ∧
      (∀ i, ∀ t ∈ Icc (1-δ) (1+δ), ∀ x : E, φ i (t,x) = (right i).embed 1 (t,x)) ∧
      Nonempty (TubeCharts φ (fun _ => slab M) ε) := by
  obtain ⟨r⟩ := route hf hg M
  obtain ⟨φ,ε,δ,hd,he,hb,_,hl,hr,h⟩ := straight_arc_charts (a := r.arc)
    (fun i => Eventually.of_forall (r.smooth_arc i)) (fun i t _ => r.regular_arc i t)
    r.injective r.disjoint (fun _ => slab_closed M) r.avoids
    (fun i => r.collar_start i (h₀ i).1 (h₀ i).2) (fun i => r.collar_end i (h₁ i).1 (h₁ i).2)
  exact ⟨φ,ε,δ,hd,he,hb,hl,hr,h⟩

end Stability.Period.Routing.Chart.Bend
