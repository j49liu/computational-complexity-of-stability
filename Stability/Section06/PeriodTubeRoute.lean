import Stability.Section06.PeriodTubeBend
import Stability.Section06.PeriodTubeCenters

/-! # Disjoint smooth arcs with prescribed ends on two parallel planes

An upper bend takes each exit to a line beyond the boxes. In the
middle the height identifies the time. The lower bend brings each
line to its assigned entrance. The two sets of ports can have
arbitrary relative positions, including equal projections. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Bend
open Filter Set Topology Real
open Stability.Period.Routing.Cross (U)
open Stability.Period.Section (E)
open scoped ContDiff

variable {ι : Type*} {f g : ι → E} {M : ℝ}

structure Route (f g : ι → E) (M : ℝ) where
  v : E
  w : E
  h : ι → ℝ → E
  first : v 0 ≠ 0
  last : w 0 ≠ 0
  top : ParallelFree f v
  bottom : ParallelFree g w
  regular : ∀ i, ContDiff ℝ ∞ (h i)
  start : ∀ i t, t ≤ 1/4 → h i t = outer f v i
  finish : ∀ i t, 3/4 ≤ t → h i t = outer g w i
  outside : ∀ i t, M < h i t 0
  distinct : ∀ t, Function.Injective (fun i => h i t)

theorem route [Finite ι] (hf : Function.Injective f) (hg : Function.Injective g) (M : ℝ) :
    Nonempty (Route f g M) := by
  obtain ⟨v,hv,hi,hm,hd⟩ := direction hf M
  obtain ⟨w,hw,hj,hn,he⟩ := direction hg M
  obtain ⟨h,hc,h₀,h₁,hM,hu⟩ := smooth_center_motion hd he hm hn
  exact ⟨⟨v,w,h,hv,hw,hi,hj,hc,h₀,h₁,hM,hu⟩⟩

namespace Route
variable (r : Route f g M) (i : ι) {s t : ℝ}

def center (t : ℝ) : U :=
  ![r.h i (t-11/2) 0, r.h i (t-11/2) 1, 6-t]

def path (t : ℝ) : U :=
  if t ≤ 5 then turn (f i) r.v 1 t else
  if 7 ≤ t then turn (g i) r.w (-1) (12-t) else r.center i t

theorem upper (ht : t ≤ 5) : r.path i t = turn (f i) r.v 1 t := ite_eq_left ht

theorem lower (ht : 7 ≤ t) : r.path i t = turn (g i) r.w (-1) (12-t) := by
  rw [path,ite_eq_right (by linarith : ¬t ≤ 5),ite_eq_left ht]

theorem between (ht : t ∈ Icc (4:ℝ) 8) : r.path i t = r.center i t := by
  obtain ⟨ha,hb⟩ := ht
  unfold path
  split
  · simp [turn,center,shift_final ha,level_late (by linarith : 2 ≤ t),
      r.start i _ (by linarith : t-11/2 ≤ 1/4),outer]
  split
  · simp [turn,center,shift_final (by linarith : 4 ≤ 12-t),level_late (by linarith : 2 ≤ 12-t),
      r.finish i _ (by linarith : 3/4 ≤ t-11/2),outer]
    ring
  rfl

theorem local_path (t : ℝ) :
    ContDiffAt ℝ ∞ (r.path i) t ∧ deriv (r.path i) t ≠ 0 := by
  rcases lt_or_ge t 5 with h|h
  · have he : r.path i =ᶠ[𝓝 t] turn (f i) r.v 1 :=
      by filter_upwards [gt_mem_nhds h] with s hs using r.upper i (le_of_lt hs)
    rw [he.deriv_eq]
    exact ⟨(smooth ..).contDiffAt.congr_of_eventuallyEq he,Bend.regular _ r.first one_ne_zero t⟩
  rcases lt_or_ge 7 t with k|k
  · let b := turn (g i) r.w (-1)
    let a := fun t : ℝ => 12-t
    have he : r.path i =ᶠ[𝓝 t] b ∘ a :=
      by filter_upwards [lt_mem_nhds k] with s hs using r.lower i (le_of_lt hs)
    have ha : HasDerivAt a (-1) t := by simpa [a] using (hasDerivAt_id' t).const_sub 12
    have hb : ContDiff ℝ ∞ b := smooth ..
    have hd := ((hb.differentiable (by simp) (a t)).hasDerivAt.scomp t ha)
    refine ⟨(hb.comp (by unfold a; fun_prop : ContDiff ℝ ∞ a)).contDiffAt.congr_of_eventuallyEq he,?_⟩
    rw [he.deriv_eq,hd.deriv]
    exact smul_ne_zero (by norm_num) (Bend.regular _ r.last (by norm_num) _)
  have he : r.path i =ᶠ[𝓝 t] r.center i :=
    by filter_upwards [Icc_mem_nhds (by linarith : 4 < t) (by linarith : t < 8)] with u ht using r.between i ht
  have hc : ContDiff ℝ ∞ (r.center i) := by
    have hm := r.regular i
    apply contDiff_pi.mpr
    intro k
    fin_cases k <;> simp [center] <;> fun_prop
  refine ⟨hc.contDiffAt.congr_of_eventuallyEq he,?_⟩
  rw [he.deriv_eq]
  intro hz
  have hd := hasDerivAt_pi.mp (hc.differentiable (by simp) t).hasDerivAt 2
  have hn : HasDerivAt (fun u => r.center i u 2) (-1) t := by
    simpa [center] using (hasDerivAt_id' t).const_sub 6
  have hne : (-1:ℝ) = 0 := (hn.unique hd).trans (congrFun hz 2)
  norm_num at hne

theorem above (ht : t ∈ Icc (0:ℝ) 5) : 1 ≤ r.path i t 2 := by
  rw [r.upper i ht.2]
  simpa [turn] using level_ge ht

theorem below (ht : t ∈ Icc (7:ℝ) 12) : r.path i t 2 ≤ -1 := by
  rw [r.lower i ht.1]
  change (-1:ℝ) * level (12-t) ≤ -1
  linarith [level_ge (t := 12-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩]

theorem middle (ht : t ∈ Ioo (5:ℝ) 7) : r.path i t 2 = 6-t ∧ M < r.path i t 0 := by
  rw [r.between i ⟨by linarith [ht.1],by linarith [ht.2]⟩]
  exact ⟨rfl,r.outside i _⟩

theorem unique_path {i j : ι} (hs : s ∈ Icc (0:ℝ) 12) (ht : t ∈ Icc (0:ℝ) 12)
    (he : r.path i s = r.path j t) : i = j ∧ s = t := by
  have hz := congrFun he 2
  have top {i : ι} {t} (ht : t ∈ Icc (0:ℝ) 12) : 1 ≤ r.path i t 2 ↔ t ≤ 5 := by
    refine ⟨fun h => ?_,fun h => r.above i ⟨ht.1,h⟩⟩
    by_contra! h'
    rcases lt_or_ge t 7 with k|k
    · linarith [(r.middle i ⟨h',k⟩).1]
    linarith [r.below i ⟨k,ht.2⟩]
  have bot {i : ι} {t} (ht : t ∈ Icc (0:ℝ) 12) : r.path i t 2 ≤ -1 ↔ 7 ≤ t := by
    refine ⟨fun h => ?_,fun h => r.below i ⟨h,ht.2⟩⟩
    by_contra! h'
    rcases lt_or_ge 5 t with k|k
    · linarith [(r.middle i ⟨k,h'⟩).1]
    linarith [r.above i ⟨ht.1,k⟩]
  have h₁ : s ≤ 5 ↔ t ≤ 5 := by rw [← top (i := i) hs,← top (i := j) ht,hz]
  have h₂ : 7 ≤ s ↔ 7 ≤ t := by rw [← bot (i := i) hs,← bot (i := j) ht,hz]
  rcases le_or_gt s 5 with u|u
  · rw [r.upper i u,r.upper j (h₁.mp u)] at he
    exact unique_turn r.top r.first one_ne_zero he
  rcases le_or_gt 7 s with l|l
  · rw [r.lower i l,r.lower j (h₂.mp l)] at he
    obtain ⟨h,k⟩ := unique_turn r.bottom r.last (by norm_num) he
    exact ⟨h,by linarith⟩
  have u' : 5 < t := lt_of_not_ge (mt h₁.mpr u.not_ge)
  have l' : t < 7 := lt_of_not_ge (mt h₂.mpr l.not_ge)
  have k : s = t := by linarith [(r.middle i ⟨u,l⟩).1,(r.middle j ⟨u',l'⟩).1]
  subst t
  have h : s ∈ Icc (4:ℝ) 8 := ⟨by linarith,by linarith⟩
  rw [r.between i h,r.between j h] at he
  refine ⟨r.distinct (s-11/2) ?_,rfl⟩
  funext k
  fin_cases k
  · exact congrFun he 0
  · exact congrFun he 1

end Route
end Stability.Period.Routing.Chart.Bend
