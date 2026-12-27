import Stability.Section06.PeriodSegmentTiming

/-! # Concrete generators of the chart motion

Keep the phases of both ovals in the conclusion of the realization
theorem. This makes the cut tests on a word reducible to tests on
the circle and the two explicit periodic parametrizations. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Pull Set Real

variable {x y : ℝ}

theorem circle_smooth (hx : Branch.Small 1 x) (hy : Branch.Small 4 y) (t : ℝ) :
    ContDiffAt ℝ 2 (chart (Pull.Circle.path x y)) t := by
  have hu : ContDiffAt ℝ 2 Branch.U t := by unfold Branch.U; fun_prop
  have hv : ContDiffAt ℝ 2 Branch.V t := by unfold Branch.V; fun_prop
  have height_smooth {c r : ℝ} (hr : Branch.Small c r) :
      ContDiffAt ℝ 2 (fun s => Branch.height c s r) t := by
    have hd : ContDiffAt ℝ 2 (fun s => Branch.disc (Branch.K c r) (Branch.U s) (Branch.V s)) t := by
      unfold Branch.disc
      fun_prop
    exact (hd.sqrt (hr.safe t (right_mem_Icc.mpr hr.radius)).ne').neg
  apply contDiffAt_pi.mpr
  intro k
  cases k
  · exact hu
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact height_smooth hx
  · exact height_smooth hy
  · exact hv

theorem circle_avoids (hx : Branch.Small 1 x) (hy : Branch.Small 4 y)
    (hp : 0 < x) (hq : 0 < y) (t : ℝ) :
    Factors.split (chart (Pull.Circle.path x y) t) ≠ 0 := by
  change 2*x^2*Branch.height 4 t y + y^2*Branch.height 1 t x ≠ 0
  exact (add_neg (mul_neg_of_pos_of_neg (by positivity) (hy.lift t).2.1)
    (mul_neg_of_pos_of_neg (by positivity) (hx.lift t).2.1)).ne

private theorem back_iff (a : Actions) (u v : ℝ × ℝ) :
    u = a.step v .base ↔ v = a.step u .back := by
  constructor <;> intro h <;> rw [h] <;> apply Prod.ext <;> simp only [Actions.step]
  · linear_combination (v.1-a.P)*a.hbc
  · linear_combination v.2*a.hbc
  · linear_combination (u.1-a.P)*a.hbc
  · linear_combination u.2*a.hbc

theorem generators (hx : Branch.Small 1 x) (hy : Branch.Small 4 y) :
    ∃ (s : Pull.System x y) (a b : ℝ),
      s.paths .base = Pull.Circle.path x y ∧
      s.paths .back = (Pull.Circle.path x y).reverse ∧
      s.paths .first = Pull.Oval.left Pull.Oval.width a y (Pull.height 4 y) ∧
      s.paths .unfirst = (s.paths .first).reverse ∧
      s.paths .second = Pull.Oval.right 1 b x (Pull.height 1 x) ∧
      s.paths .unsecond = (s.paths .second).reverse := by
  obtain ⟨a,ha,ha',ha₁,ha₁',ca⟩ :=
    Pull.Oval.ends Pull.Oval.width_pos.ne' Pull.Oval.width_four hx
  have h₄ : 4*(1:ℝ)^4 = 4 := by norm_num
  obtain ⟨b,hb,hb',hb₁,hb₁',cb⟩ := Pull.Oval.ends one_ne_zero h₄ hy
  let l := Pull.Oval.left Pull.Oval.width a y (Pull.height 4 y)
  let r := Pull.Oval.right 1 b x (Pull.height 1 x)
  have hl : l.Based x y := by
    refine ⟨Pull.Oval.left_path Pull.Oval.width_pos.ne' Pull.Oval.width_four _ _ _ cb,?_,?_⟩
    · simp [l,Param.atRef,Pull.Oval.left,ha,ha']
    · simp [l,Param.atRef,Pull.Oval.left,ha₁,ha₁']
  have hr : r.Based x y := by
    refine ⟨Pull.Oval.right_path one_ne_zero h₄ _ _ _ ca,?_,?_⟩
    · simp [r,Param.atRef,Pull.Oval.right,hb,hb']
    · simp [r,Param.atRef,Pull.Oval.right,hb₁,hb₁']
  have hc := Pull.Circle.based hx hy
  let paths : Loop → Param ℝ
    | .base => Pull.Circle.path x y
    | .back => (Pull.Circle.path x y).reverse
    | .first => l
    | .unfirst => l.reverse
    | .second => r
    | .unsecond => r.reverse
  have based : ∀ k, (paths k).Based x y := by
    intro k
    cases k
    · exact hc
    · exact hc.reverse
    · exact hl
    · exact hl.reverse
    · exact hr
    · exact hr.reverse
  obtain ⟨A,_,_,hA,_,_⟩ := Branch.exact_generators hx hy
  let act : Actions := ⟨A.P,Pull.Oval.width*Pull.Oval.period,A.b,A.c,
    mul_pos Pull.Oval.width_pos Pull.Oval.positive,A.hc,A.hbc⟩
  have base (u v) : Law.Carries ((Pull.Circle.path x y).law 1) u v ↔ v = act.step u .base := by
    rw [Pull.Circle.law hx hy]
    exact hA u v
  have first (u v) : Law.Carries (l.law 1) u v ↔ v = (u.1 + act.p,u.2) := by
    rw [Pull.Oval.left_law Pull.Oval.width_pos.ne' Pull.Oval.width_four,Pull.Oval.shift]
  have second (u v) : Law.Carries (r.law 1) u v ↔ v = (u.1 + √2*act.p,u.2) := by
    have hsc : √2*act.p = Pull.Oval.period := by
      change √2*(Pull.Oval.width*Pull.Oval.period) = _
      rw [← mul_assoc,Pull.Oval.scale,one_mul]
    rw [Pull.Oval.right_law one_ne_zero h₄,Pull.Oval.shift,one_mul,hsc]
  refine ⟨⟨act,paths,based,?_⟩,a,b,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro k u v
  cases k <;> simp only [paths]
  · exact base u v
  · rw [Param.reverse_iff hc,base,back_iff]
  · exact first u v
  · rw [Param.reverse_iff hl,first,Actions.step,Prod.ext_iff,Prod.ext_iff,eq_sub_iff_add_eq]
    exact and_congr eq_comm eq_comm
  · exact second u v
  · rw [Param.reverse_iff hr,second,Actions.step,Prod.ext_iff,Prod.ext_iff,eq_sub_iff_add_eq]
    exact and_congr eq_comm eq_comm

end Stability.Period.Routing.Chart.Tube.Motion
