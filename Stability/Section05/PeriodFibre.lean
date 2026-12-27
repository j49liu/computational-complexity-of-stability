import Stability.Section05.PeriodTrigOval

/-! # Exact transport on the inspection plane and the two ovals -/
noncomputable section
namespace Stability.Period.Pull
open Set Real

namespace Param

/-- No condition on either radius is required along an inspection
path. Only the common u coordinate and the sign of V matter. -/
theorem inspection {F : Param ℝ} (hf : F.path)
    (hu : ∀ t ∈ Picard.I, F.u t = 0) (hv : ∀ t ∈ Picard.I, 0 < F.V t)
    (hi : F.V 0 = 1) (a : Actions) (l r : ℝ) {z : ℝ × ℝ}
    (h : Law.Carries (F.law 1) (a.code l r) z) :
    z.2 = a.kappa * (F.V 1)^(1/4:ℝ) * (r-l) := by
  obtain ⟨x,y,h₀,rfl,hd⟩ := h
  apply a.plane_read (X := y)
    (fun t ht => ⟨hv _ ht,((hf t ht).V).differentiableAt one_ne_zero⟩) hi _
    (congrArg Prod.snd h₀)
  intro t ht
  convert! (hd t ht).2 using 1
  have hn := hv t ht
  have hD : D 1 F.V t = deriv F.V t := rfl
  simp [Law.row₂,Law.lin₂,law,m,Pull.a,Pull.h,Q,Extension.second,Extension.H,hu t ht,hD]
  field_simp

end Param

namespace Oval

def push (d s t : ℝ) : Law := ⟨0,0,0,d*density (t+s),0⟩

theorem shift (d s : ℝ) (u v : ℝ × ℝ) :
    Law.Carries (push d s) u v ↔ v = (u.1+d*period,u.2) := by
  have hi : Continuous (fun t => density (t+s)) := continuous_density.comp (by fun_prop)
  have hf : Law.Regular (push d s) :=
    ⟨continuousOn_const,continuousOn_const,continuousOn_const,
     (hi.const_mul _).continuousOn,continuousOn_const⟩
  have change (x y : ℝ → ℝ) (h : Law.Solves (push d s) x y) :
      (x 1,y 1) = (x 0+d*period,y 0) := by
    have hx (t) (ht : t ∈ Picard.I) : HasDerivAt x (d*density (t+s)) t := by
      simpa [push,Law.row₁,Law.lin₁] using (h t ht).1
    have hy (t) (ht : t ∈ Picard.I) : HasDerivAt y 0 t := by
      simpa [push,Law.row₂,Law.lin₂] using (h t ht).2
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := x)
      (f' := fun t => d*density (t+s)) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hx)
      ((hi.const_mul _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul,shifted] at he
    exact Prod.ext (by dsimp; linarith) (Angle.endpoints zero_le_one hy).symm
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact change x y h
  rintro rfl
  obtain ⟨x,y,hx,hy,h⟩ := hf.exists_solution u.1 u.2
  exact ⟨x,y,Prod.ext hx hy,by rw [change x y h,hx,hy],h⟩

def left (d s R Y : ℝ) : Param ℝ :=
  ⟨fun _ => 0,fun _ => 1,fun t => r d (t+s),fun t => y (t+s),fun _ => R,fun _ => Y⟩

def right (d s R Y : ℝ) : Param ℝ :=
  ⟨fun _ => 0,fun _ => 1,fun _ => R,fun _ => Y,fun t => r d (t+s),fun t => y (t+s)⟩

variable {d c : ℝ} (hd : d ≠ 0) (hc : 4*d^4 = c)
include hd hc

theorem moving (s t : ℝ) :
    P c (fun _ => 0) (fun _ => 1) (fun t => r d (t+s)) (fun t => y (t+s)) 1 t =
      d * density (t+s) := by
  have h₁ := (der d (t+s)).1
  have h₂ := (der d (t+s)).2
  have h := (hasDerivAt_id' t).add_const s
  have hr : D 1 (fun t => r d (t+s)) t = d*(4*π*C (t+s)) := by
    simpa only [mul_one] using! (h₁.comp t h).deriv
  have hy : D 1 (fun t => y (t+s)) t = 8*π*S (t+s)^3/L (t+s) := by
    simpa only [mul_one] using! (h₂.comp t h).deriv
  unfold P k
  rw [hr,hy,D_const,D_const]
  exact force hd hc _

omit hd hc

theorem fixed (c R Y t : ℝ) :
    P c (fun _ => 0) (fun _ => 1) (fun _ => R) (fun _ => Y) 1 t = 0 := by
  simp [P,Extension.first,Extension.H,D_const]

theorem left_law (hd : d ≠ 0) (hc : 4*d^4 = 1) (s R Y : ℝ) :
    (left d s R Y).law 1 = push d s := by
  funext t
  simp [Param.law,left,a,h,m,b,Extension.beta,Extension.H,D_const,Q,
    Extension.second,moving hd hc,fixed,push]

theorem right_law (hd : d ≠ 0) (hc : 4*d^4 = 4) (s R Y : ℝ) :
    (right d s R Y).law 1 = push d s := by
  funext t
  simp [Param.law,right,a,h,m,b,Extension.beta,Extension.H,D_const,Q,
    Extension.second,moving hd hc,fixed,push]

theorem left_path (hd : d ≠ 0) (hc : 4*d^4 = 1) (s R Y : ℝ)
    (h : curve 0 1 Y (R^4/4)) : (left d s R Y).path := by
  intro t _
  obtain ⟨hr,hy⟩ := smooth d (t+s)
  exact ⟨contDiffAt_const,contDiffAt_const,
    (hr.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp t (f := fun t => t+s) (by fun_prop),
    (hy.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp t (f := fun t => t+s) (by fun_prop),
    contDiffAt_const,contDiffAt_const,by norm_num [left],equation hd hc _,h⟩

theorem right_path (hd : d ≠ 0) (hc : 4*d^4 = 4) (s R Y : ℝ)
    (h : curve 0 1 Y (R^4/1)) : (right d s R Y).path := by
  intro t _
  obtain ⟨hr,hy⟩ := smooth d (t+s)
  exact ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const,
    (hr.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp t (f := fun t => t+s) (by fun_prop),
    (hy.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp t (f := fun t => t+s) (by fun_prop),
    by norm_num [right],h,equation hd hc _⟩

end Oval
end Stability.Period.Pull
