import Stability.Section05.PeriodFibre

/-! # Three closed paths at a common point off the cuts -/
noncomputable section
namespace Stability.Period.Pull
open Set Real

def height (c x : ℝ) := Branch.Y (x^4/c) 0 1

namespace Param

def atRef (p : Param ℝ) (x y t : ℝ) : Prop :=
  p.u t = 0 ∧ p.V t = 1 ∧ p.r t = x ∧ p.y t = height 1 x ∧
  p.R t = y ∧ p.Y t = height 4 y

structure Based (p : Param ℝ) (x y : ℝ) : Prop where
  path : p.path
  start : p.atRef x y 0
  finish : p.atRef x y 1

def reverse (p : Param ℝ) := p.comp (fun t => 1-t)

variable {p : Param ℝ} {x y : ℝ}

theorem Based.reverse (h : p.Based x y) : p.reverse.Based x y := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have ht' : 1-t ∈ Picard.I := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    exact (h.path _ ht').comp (p := fun t => 1-t) (t := t) (by fun_prop)
  · simpa [Param.reverse,comp,atRef] using h.finish
  simpa [Param.reverse,comp,atRef] using h.start

theorem reverse_travel (h : p.path) {u v : ℝ × ℝ} (hu : Law.Carries (p.law 1) u v) :
    Law.Carries (p.reverse.law 1) v u := by
  obtain ⟨f,g,hf,hg,hs⟩ := hu
  refine ⟨fun t => f (1-t),fun t => g (1-t),by simpa,by simpa,?_⟩
  intro t ht
  have ht' : 1-t ∈ Picard.I := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hd := (hasDerivAt_id' t).const_sub 1
  have he := law_comp (p := fun t => 1-t) (t := t) (h _ ht') hd
  obtain ⟨ha,hb⟩ := hs _ ht'
  have hn (f : ℝ → ℝ) : D (-1) f (1-t) = - D 1 f (1-t) := map_neg _ _
  have hw : p.law (-1) (1-t) =
      let L := p.law 1 (1-t)
      (⟨-L.a,-L.b,-L.c,-L.p,-L.q⟩ : Law) := by
    have hh : Pull.h p.u p.V (-1) (1-t) = -Pull.h p.u p.V 1 (1-t) := by
      unfold Pull.h Extension.H
      rw [hn,hn]
      ring
    have hβ : b p.u p.V (-1) (1-t) = -b p.u p.V 1 (1-t) := by
      unfold b Extension.beta
      rw [hn,hn]
      ring
    have hp (c : ℝ) (R Y : ℝ → ℝ) : P c p.u p.V R Y (-1) (1-t) =
        -P c p.u p.V R Y 1 (1-t) := by
      unfold P Extension.first
      unfold Pull.h at hh
      rw [hh,hn,hn]
      ring
    have hq (c : ℝ) (R Y : ℝ → ℝ) : Q c p.u p.V R Y (-1) (1-t) =
        -Q c p.u p.V R Y 1 (1-t) := by
      have hq' (v) : Q c p.u p.V R Y v (1-t) =
          B c p.u R (1-t) * P c p.u p.V R Y v (1-t) +
          R (1-t) * p.u (1-t)^2 * Y (1-t) * b p.u p.V v (1-t) := rfl
      rw [hq',hq',hp,hβ]
      ring
    simp only [law,m,a,hh,hβ,hp,hq]
    congr 1 <;> ring
  unfold reverse
  rw [he,hw]
  constructor
  · convert! ha.comp t hd using 1
    simp only [Law.row₁,Law.lin₁]
    ring
  convert! hb.comp t hd using 1
  simp only [Law.row₂,Law.lin₂]
  ring

theorem reverse_iff (hp : p.Based x y) (u v : ℝ × ℝ) :
    Law.Carries (p.reverse.law 1) u v ↔ Law.Carries (p.law 1) v u := by
  refine ⟨fun h => ?_,reverse_travel hp.path⟩
  have he : p.reverse.reverse = p := by
    cases p
    simp [reverse,comp,Function.comp_def]
  simpa only [he] using reverse_travel hp.reverse.path h

end Param

namespace Circle
open Branch

def path (x y : ℝ) : Param ℝ :=
  ⟨U,V,fun _ => x,fun t => Branch.height 1 t x,fun _ => y,fun t => Branch.height 4 t y⟩

variable {x y : ℝ} (hx : Small 1 x) (hy : Small 4 y)
include hx hy

theorem based : (path x y).Based x y := by
  refine ⟨?_,?_,?_⟩
  · intro t _
    have hu : ContDiffAt ℝ 1 U t := by unfold U; fun_prop
    have hv : ContDiffAt ℝ 1 V t := by unfold V; fun_prop
    have hg {c R : ℝ} (h : Small c R) :
        ContDiffAt ℝ 1 (fun a => Branch.height c a R) t := by
      have hh : ContDiffAt ℝ 1 (fun a => disc (K c R) (U a) (V a)) t := by
        unfold disc
        fun_prop
      exact (hh.sqrt (h.safe t (right_mem_Icc.mpr h.radius)).ne').neg
    exact ⟨hu,hv,contDiffAt_const,hg hx,contDiffAt_const,hg hy,
      denominator t,(hx.lift t).1,(hy.lift t).1⟩
  · simp [Param.atRef,path,Branch.height,Pull.height,U,V,K]
  simp [Param.atRef,path,Branch.height,Pull.height,U,V,K]

theorem law : (path x y).law 1 = Branch.law x y := by
  funext t
  have hu : D 1 U t = dU t := (U_deriv t).deriv
  have hv : D 1 V t = dV t := (V_deriv t).deriv
  have hr : D 1 (fun t => Branch.height 1 t x) t = Ydot 1 t x := (hx.lift t).2.2.1.deriv
  have hR : D 1 (fun t => Branch.height 4 t y) t = Ydot 4 t y := (hy.lift t).2.2.1.deriv
  obtain ⟨ha,hb,hc⟩ := coefficients t
  simp only [Param.law,path,Branch.law,a,Pull.h,Pull.b,m,P,Q,hu,hv,hr,hR,D_const,
    ha,hb,hc,Branch.h,Branch.b,neg_one_mul]
  rfl

end Circle
end Stability.Period.Pull
