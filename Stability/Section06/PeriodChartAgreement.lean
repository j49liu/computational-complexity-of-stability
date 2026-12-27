import Stability.Section06.PeriodChartTrackedNetwork

/-! # Agreement with the negative-sheet connector in each box -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Topology Filter
open Pull (Param Sq)
open Pull.Param (travel Homotopic)

def slide (z w : Z) (a : Sq) := line (restore (line z w a.2)) (line z w a.2) a.1

theorem line_ball {z w : Z} {δ : ℝ} (hw : dist w z < δ) {t : ℝ}
    (ht : t ∈ Picard.I) : dist (line z w t) z < δ := by
  have hd := dist_nonneg.trans_lt hw
  exact convex_ball z δ (Metric.mem_ball_self hd) (Metric.mem_ball.mpr hw)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem agreement {z : Z} (hz : Negative z) :
    ∃ δ > 0, ∀ w : Z, dist w z < δ → OnCurves w →
      Pull.Param.Deform [short z w] [connect z w] := by
  have hp : z ∈ Surface := add_pos_of_pos_of_nonneg (sq_pos_of_pos hz.pos) (by positivity)
  have hm := domain_mem hz.curves hp
  obtain ⟨ε,hε,he⟩ := hz.near
  have ho : IsOpen Patch := by
    have hd (i : Output) (c : ℝ) : Continuous (fun u : Z => rad u i c) := by unfold rad; fun_prop
    exact (isOpen_lt continuous_const (continuous_apply _)).inter
      ((isOpen_lt continuous_const (hd _ _)).inter (isOpen_lt continuous_const (hd _ _)))
  obtain ⟨ε',hε',hpatch'⟩ := Metric.isOpen_iff.mp ho z hz.patch
  let b := min ε ε'
  have hb := lt_min hε hε'
  have hpatch : Metric.ball z b ⊆ Patch := (Metric.ball_subset_ball (min_le_right _ _)).trans hpatch'
  obtain ⟨ρ,hρ,hr⟩ := Metric.isOpen_iff.mp domain_open z hm
  obtain ⟨τ,hτ,ht⟩ := Metric.continuousAt_iff.mp (restore_smooth hm).continuousAt b hb
  rw [restore_fixed hz.curves] at ht
  refine ⟨_,lt_min hb (lt_min hρ hτ),fun w hw hc => ?_⟩
  have hfit : Fits z w := fun t t' =>
    hr (Metric.mem_ball.mpr (line_ball (lt_min_iff.mp (lt_min_iff.mp hw).2).1 t'))
  have hneg (t) (h : t ∈ Picard.I) : Negative (restore (line z w t)) :=
    (he _ ((ht (line_ball (lt_min_iff.mp (lt_min_iff.mp hw).2).2 h)).trans_le (min_le_left _ _))
      (restore_curves (hfit _ h))).1
  have hrestore := ht
  have hi := (he _ ((lt_min_iff.mp hw).1.trans_le (min_le_left _ _)) hc).2
  have hh : (branch (slide z w)).strip := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have ht' := ht
    have er : dist (restore (line z w t)) z < b := by
      exact hrestore (line_ball (lt_min_iff.mp (lt_min_iff.mp hw).2).2 ht')
    have el := line_ball (lt_min_iff.mp hw).1 ht'
    have hnear : dist (slide z w (s,t)) z < b :=
      convex_ball z b (Metric.mem_ball.mpr er) (Metric.mem_ball.mpr el)
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hd : ContDiffAt ℝ 2 (fun a : Sq => line z w a.2) (s,t) := by unfold line; fun_prop
    have hf : ContDiffAt ℝ 2 (fun a : Sq => restore (line z w a.2)) (s,t) :=
      (restore_smooth (hfit t ht')).comp (s,t) (f:= fun a : Sq => line z w a.2) hd
    apply branch_valid
    · unfold slide
      simp only [show ∀ x y t, line x y t = (1-t) • x + t • y from fun _ _ _ => rfl] at *
      fun_prop
    · exact hpatch (Metric.mem_ball.mpr hnear)
  have hi₀ : Pull.Param.Same (short z w) ((branch (slide z w)).slice 0) := by
    constructor <;> intro t ht <;>
      simp [short,coords,Pull.Param.slice,Pull.Param.comp,branch,slide,(hneg t ht).one,
        (hneg t ht).four,Real.sqrt_sq_eq_abs,abs_of_neg (hneg t ht).y,abs_of_neg (hneg t ht).Y]
  have hi₁ : Pull.Param.Same ((branch (slide z w)).slice 1) (connect z w) := by
    constructor <;> intro t _ <;>
      simp [connect,Pull.Param.slice,Pull.Param.comp,branch,slide]
  have hs (t : ℝ) (h : line z w t = z ∨ line z w t = w) :
      Pull.Param.Still ((branch (slide z w)).track t) := by
    intro r _
    have eq (x : Z) (u : ℝ) : line x x u = x := by
      rw [line,← add_smul,sub_add_cancel,one_smul]
    rcases h with h|h <;>
      simp [Pull.Param.track,Pull.Param.comp,branch,slide,h,
        restore_fixed hz.curves,restore_fixed hc,eq]
  exact .trans (.equal hfit.path (hh.slice (left_mem_Icc.mpr zero_le_one)) hi₀)
    (.trans (.film (.one hh) (hs 0 (Or.inl (line_left _ _))) (hs 1 (Or.inr (line_right _ _))))
      (.equal (hh.slice (right_mem_Icc.mpr zero_le_one)) (connect_path hi) hi₁))

end Stability.Period.Routing.Chart

namespace Stability.Period.Routing.Chart
open Routing.Cross

theorem Realized.vertex_iff {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K T L} {p : U → Z} (h : n.Tracks p) {z : Z} (hz : Negative z) :
    ∃ δ > 0, ∀ x ∈ K, p x = z → dist (n.F x) z < δ →
      ∀ (a : Actions) (v : ℝ × ℝ), n.Vertex a z x v ↔
        v = (n.codes p a x true,n.codes p a x false) := by
  obtain ⟨δ,hδ,he⟩ := agreement hz
  refine ⟨δ,hδ,fun x hx hp hd a v => ?_⟩
  subst z
  have hh := he _ hd (n.clear.valid.curves x (n.subset hx))
  obtain ⟨u,hu⟩ := n.reads_iff (P:=[short (p x) (n.F x)]) (by
    simpa using (h.fit _ hx).path) a x
  have hv : (n.codes p a x true,n.codes p a x false) = u :=
    (hu _).mp (h.readback a hx)
  rw [hv,← hu,Realized.Vertex,Realized.Reads,Realized.Reads,hh.invariant]

end Stability.Period.Routing.Chart
