import Stability.Section06.PeriodChartMoving
import Stability.Section06.PeriodChartInspection

/-! # Explicit local connectors on the negative sheets

Interpolate the four independent coordinates and then restore the two
negative ordinates. The connectors give actual smooth strips between
the reference point and a moving endpoint. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Filter Topology
open Pull (Param Sq)

theorem read_two (p : Poly) (x : U) : ContDiffAt ℝ 2 (read p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show read (MvPolynomial.C a : Poly) = fun _ => (a:ℝ) by funext; simp [read]]
    exact contDiffAt_const
  | add p q hp hq =>
    rw [show read (p+q) = fun z => read p z + read q z by funext z; simp [read]]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show read (p*MvPolynomial.X i) = fun z => read p z * z i by funext z; simp [read]]
    exact hp.mul (by fun_prop)

theorem Valid.two {K : Set U} {F : U → Z} (h : Valid K F) {x : U} (hx : x ∈ K) :
    ContDiffAt ℝ 2 F x := by
  apply contDiffAt_pi.mpr
  intro i
  obtain ⟨p,q,hh⟩ := h.reg i
  apply ((read_two p x).div (read_two q x) (hh x hx).self_of_nhds.1).congr_of_eventuallyEq
  filter_upwards [hh x hx] with w hw
  exact (eq_div_iff hw.1).mpr hw.2

def rad (z : Z) (i : Output) (c : ℝ) :=
  let k := z i ^ 4 / c
  1 - 4*k*z .base - 4*k^2*z .angle^4

def Patch := {z : Z | 0 < z .base ∧ 0 < rad z .radius₁ 1 ∧ 0 < rad z .radius₂ 4}

structure Negative (z : Z) : Prop where
  curves : OnCurves z
  pos : 0 < z .base
  y : z .ordinate₁ < 0
  Y : z .ordinate₂ < 0

def line (z w : Z) (t : ℝ) := (1-t) • z + t • w

@[simp] theorem line_left (z w : Z) : line z w 0 = z := by simp [line]
@[simp] theorem line_right (z w : Z) : line z w 1 = w := by simp [line]

variable {z w : Z}

theorem Negative.one (h : Negative z) : rad z .radius₁ 1 = z .ordinate₁ ^ 2 := by
  simpa only [rad,div_one] using! h.curves.1.symm

theorem Negative.four (h : Negative z) : rad z .radius₂ 4 = z .ordinate₂ ^ 2 :=
  h.curves.2.symm

theorem Negative.patch (h : Negative z) : z ∈ Patch :=
  ⟨h.pos,h.one.symm ▸ sq_pos_of_ne_zero h.y.ne,h.four.symm ▸ sq_pos_of_ne_zero h.Y.ne⟩

theorem Negative.near (h : Negative z) :
    ∃ δ > 0, ∀ w, dist w z < δ → OnCurves w → Negative w ∧
      ∀ t ∈ Law.segment, line z w t ∈ Patch := by
  have ho : IsOpen Patch := by
    have hd (i : Output) (c : ℝ) : Continuous (fun u : Z => rad u i c) := by unfold rad; fun_prop
    unfold Patch
    exact (isOpen_lt continuous_const (continuous_apply _)).inter
      ((isOpen_lt continuous_const (hd _ _)).inter (isOpen_lt continuous_const (hd _ _)))
  have hh : IsOpen {u : Z | u ∈ Patch ∧ u .ordinate₁ < 0 ∧ u .ordinate₂ < 0} :=
    ho.inter ((isOpen_lt (continuous_apply _) continuous_const).inter
      (isOpen_lt (continuous_apply _) continuous_const))
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp hh z ⟨h.patch,h.y,h.Y⟩
  refine ⟨δ,hd,fun w hw hc => ?_⟩
  have hv := hδ (Metric.mem_ball.mpr hw)
  refine ⟨⟨hc,hv.1.1,hv.2.1,hv.2.2⟩,fun t ht => ?_⟩
  exact (hδ (convex_ball z δ (Metric.mem_ball_self hd) (Metric.mem_ball.mpr hw)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def branch (f : E → Z) : Param E :=
  ⟨fun x => f x .angle,fun x => f x .base,fun x => f x .radius₁,
   fun x => -Real.sqrt (rad (f x) .radius₁ 1),fun x => f x .radius₂,
   fun x => -Real.sqrt (rad (f x) .radius₂ 4)⟩

theorem branch_valid {f : E → Z} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hp : f x ∈ Patch) : (branch f).Valid 2 x := by
  have hd (i : Output) (c : ℝ) : ContDiffAt ℝ 2 (fun y => rad (f y) i c) x := by
    unfold rad
    fun_prop
  have h := contDiffAt_pi.mp hf
  refine ⟨h _,h _,h _,((hd _ _).sqrt hp.2.1.ne').neg,h _,((hd _ _).sqrt hp.2.2.ne').neg,
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.1) (by positivity),?_,?_⟩
  · simp only [curve,branch,neg_sq]
    exact Real.sq_sqrt hp.2.1.le
  · simp only [curve,branch,neg_sq]
    exact Real.sq_sqrt hp.2.2.le

def connect (z w : Z) := branch (line z w)

theorem connect_path (h : ∀ t ∈ Law.segment, line z w t ∈ Patch) : (connect z w).path :=
  fun t ht => (branch_valid (f:=line z w) (by unfold line; fun_prop)
    (h t ht)).weaken (by norm_num)

theorem connect_inspection (h : ∀ t ∈ Law.segment, line z w t ∈ Patch)
    (hz : z .angle = 0) (hw : w .angle = 0) (hb : z .base = 1) :
    Inspection (connect z w) := by
  exact ⟨connect_path h,fun t _ => by simp [connect,branch,line,hz,hw],
    fun t ht => (h t ht).1,by simp [connect,branch,hb]⟩

namespace Realized

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    (n : Realized d K T L) {γ : ℝ → U} {a : Actions}

def film (z : Z) (γ : ℝ → U) : Param Sq :=
  branch (fun s => line z (n.F (γ s.1)) s.2)

theorem film_strip (hx : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (hg : ∀ t ∈ Law.segment, ContDiffAt ℝ 2 γ t)
    (h : ∀ s ∈ Law.segment, ∀ t ∈ Law.segment, line z (n.F (γ s)) t ∈ Patch) :
    (n.film z γ).strip := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  refine branch_valid ?_ (h s hs t ht)
  have hc := (n.clear.valid.two (hx s hs)).comp s (hg s hs)
  have hd : ContDiffAt ℝ 2 (fun a : Sq => n.F (γ a.1)) (s,t) :=
    hc.comp (f:=Prod.fst) (s,t) contDiffAt_fst
  unfold line
  fun_prop

theorem film_fixed (z : Z) (γ : ℝ → U) : Pull.Param.Still ((n.film z γ).track 0) := by
  intro s _
  simp [film,Pull.Param.track,Pull.Param.comp,branch]

theorem film_trace (z : Z) (hn : ∀ t ∈ Law.segment, Negative (n.F (γ t))) :
    Pull.Param.Same ((n.film z γ).track 1) (n.trace γ) := by
  constructor <;> intro t ht <;>
    simp [film,Pull.Param.track,Pull.Param.comp,branch,trace,param,
      (hn t ht).one,(hn t ht).four,Real.sqrt_sq_eq_abs,
      abs_of_neg (hn t ht).y,abs_of_neg (hn t ht).Y]

def Vertex (a : Actions) (z : Z) (x : U) (u : ℝ × ℝ) :=
  n.Reads a [connect z (n.F x)] x u

theorem vertex_conserved (hz : Negative z) :
    ∃ δ > 0, ∀ (γ : ℝ → U) (c : ℝ → ℝ),
      (∀ t ∈ Law.segment, γ t ∈ n.V) →
      (∀ t ∈ Law.segment, dist (n.F (γ t)) z < δ) →
      (∀ t ∈ Law.segment, ContDiffAt ℝ 2 γ t) →
      (∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t) →
      ∀ (a : Actions) (u v : ℝ × ℝ), n.Vertex a z (γ 0) u → n.Vertex a z (γ 1) v → u = v := by
  obtain ⟨δ,hδ,h⟩ := hz.near
  refine ⟨δ,hδ,fun γ c hx hd hs hγ a u v hu hv => ?_⟩
  have hp (t) (ht : t ∈ Law.segment) := h _ (hd t ht) (n.clear.valid.curves _ (hx t ht))
  exact n.moving_conserved hx c hγ
    (.one (n.film_strip hx hs (fun t ht => (hp t ht).2)))
    (n.film_fixed z γ) (n.film_trace z (fun t ht => (hp t ht).1)) hu hv
    (fun t ht => (hs t ht).of_le (by norm_num))

theorem vertex_display (hz : Negative z) (hu : z .angle = 0) (hb : z .base = 1) :
    ∃ δ > 0, ∀ x ∈ n.V, dist (n.F x) z < δ → read L x = 0 →
      ∀ (a : Actions) (ρ u v : ℝ) (w : List ℕ), n.Vertex a z x
        (Angle.encode ρ (w ++ [1]) u, Angle.encode ρ (w ++ [2]) v) →
        n.Display a ρ w u v x := by
  obtain ⟨δ,hδ,h⟩ := hz.near
  refine ⟨δ,hδ,fun x hx hd he a ρ u v w hv => ?_⟩
  have hi := connect_inspection (h _ hd (n.clear.valid.curves _ hx)).2 hu (n.plane x he) hb
  exact ⟨_,_,hi,by simp [connect,branch],.refl _,hv⟩

end Realized
end Stability.Period.Routing.Chart
