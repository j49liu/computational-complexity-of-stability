import Stability.Section05.PeriodInspection

/-! # Inspection for piecewise smooth connectors

Corners may lie off the inspection plane. The homotopy first
projects the whole connector, with all its seams, into that plane.
The integrating factor for X₂ then cancels at every joint. -/
noncomputable section
namespace Stability.Period.Pull.Param
open Set Real

abbrev Node := ℝ × ℝ × ℝ × ℝ

def node (p : Param ℝ) (t : ℝ) : Node := (p.u t,p.V t,p.r t,p.R t)

def wall (x : Node) : Param ℝ :=
  ⟨fun s => (1-s)*x.1,fun _ => x.2.1,fun _ => x.2.2.1,
    fun s => Branch.Y (x.2.2.1^4/1) ((1-s)*x.1) x.2.1,fun _ => x.2.2.2,
    fun s => Branch.Y (x.2.2.2^4/4) ((1-s)*x.1) x.2.1⟩

theorem wall_still {x : Node} (h : x.1 = 0) : (wall x).Still := by
  intro s _
  simp [wall,h]

/-- The four coordinates determine the negative ordinates uniquely. -/
inductive Connector : List (Param ℝ) → Node → Node → Prop where
  | one {p : Param ℝ} : p.Negative → Connector [p] (p.node 0) (p.node 1)
  | cons {p : Param ℝ} {L : List (Param ℝ)} {x y : Node} :
      p.Negative → p.node 1 = x → Connector L x y → Connector (p :: L) (p.node 0) y

def plane (p : Param ℝ) := p.retract.slice 1

variable {p : Param ℝ} {L : List (Param ℝ)} {x y : Node}

theorem Connector.chain (h : Connector L x y) :
    Chain (L.map retract) (wall x) (wall y) := by
  induction h with
  | one hp => exact .one hp.strip
  | @cons p L x y hp he _ ih =>
    have hs : Same (p.retract.track 1) (wall x) := by
      rw [← he]
      constructor <;> exact fun t _ => rfl
    exact .cons hp.strip hs ih

theorem Connector.initial (h : Connector L x y) :
    Deform L ((L.map retract).map (fun F => F.slice 0)) := by
  induction h with
  | one hp => exact .equal hp.path (hp.strip.slice (left_mem_Icc.mpr zero_le_one)) hp.original
  | @cons p L x y hp _ _ ih =>
    have he : Deform [p] [p.retract.slice 0] :=
      .equal hp.path (hp.strip.slice (left_mem_Icc.mpr zero_le_one)) hp.original
    exact he.append ih

theorem Connector.project (h : Connector L x y) (hx : x.1 = 0) (hy : y.1 = 0) :
    Deform L (L.map plane) := by
  have he := Deform.film h.chain (wall_still hx) (wall_still hy)
  simpa only [List.map_map,Function.comp_def] using! h.initial.trans he

def normalized (v : ℝ) (x : ℝ × ℝ) := x.2 / v ^ (1/4:ℝ)

theorem plane_ratio (hp : p.Negative) (u v : ℝ × ℝ)
    (hc : Law.Carries (p.plane.law 1) u v) :
    normalized (p.V 0) u = normalized (p.V 1) v := by
  obtain ⟨f,g,rfl,rfl,hg⟩ := hc
  apply Angle.endpoints (f := fun t => g t / p.V t ^ (1/4:ℝ)) zero_le_one
  intro t ht
  have hv := (hp t ht).2.1
  have hd := ((hp t ht).1.V.differentiableAt (by norm_num)).hasDerivAt
  have he : HasDerivAt g (g t * deriv p.V t / (4*p.V t)) t := by
    convert! (hg t ht).2 using 1
    have hu : p.plane.u t = 0 := by simp [plane,slice,comp,retract,shrink]
    have hD : D 1 p.plane.V t = deriv p.V t := rfl
    have hV : p.plane.V t = p.V t := rfl
    simp [Law.row₂,Law.lin₂,law,m,a,Pull.h,Q,Extension.second,Extension.H,hu,hD,hV]
    field_simp
  have hr := hd.rpow_const (p := (1/4:ℝ)) (Or.inl hv.ne')
  convert! he.div hr (by dsimp; positivity) using 1
  rw [Real.rpow_sub_one hv.ne']
  field_simp
  ring

theorem Connector.ratio (h : Connector L x y) (u v : ℝ × ℝ)
    (hc : travel (L.map plane) u v) :
    normalized x.2.1 u = normalized y.2.1 v := by
  induction h generalizing u with
  | one hp =>
    have he := hc
    simp [travel,Law.Piecewise] at he
    exact plane_ratio hp _ _ he
  | @cons p L x y hp he _ ih =>
    obtain ⟨w,hw,hl⟩ := (travel_cons p.plane (L.map plane) u v).mp hc
    have hh : normalized (p.node 0).2.1 u = normalized (p.node 1).2.1 w :=
      plane_ratio hp _ _ hw
    rw [he] at hh
    exact hh.trans (ih w hl)

theorem Connector.inspection (h : Connector L x y) (hx : x.1 = 0) (hy : y.1 = 0)
    (hv : x.2.1 = 1) (a : Actions) (l r : ℝ) {z : ℝ × ℝ}
    (hc : travel L (a.code l r) z) :
    z.2 = a.kappa * (y.2.1)^(1/4:ℝ) * (r-l) := by
  have hp : 0 < y.2.1 := by
    clear hc hy hx hv
    induction h with
    | one hf => exact (hf 1 (right_mem_Icc.mpr zero_le_one)).2.1
    | cons _ _ _ ih => exact ih
  have he := h.ratio _ _ (((h.project hx hy).invariant _ _).mp hc)
  rw [normalized,normalized,hv,Real.one_rpow,div_one,a.second_coordinate] at he
  rw [(div_eq_iff (by positivity : y.2.1 ^ (1/4:ℝ) ≠ 0)).mp he.symm]
  ring

end Stability.Period.Pull.Param
