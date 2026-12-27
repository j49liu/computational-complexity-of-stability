import Stability.Section05.PeriodConnector
import Stability.Section05.PeriodOriginal

/-! # A neighborhood for recovering the codes

The four independent coordinates give a neighborhood on the two
negative sheets. Every nearby point on u = 0 is reached by lifting
a straight segment in these coordinates. -/
noncomputable section
namespace Stability.Period.Pull
open Filter Topology Real Branch

namespace Param

def line (x y t : ℝ) := (1-t)*x + t*y

theorem line_smooth (x y t : ℝ) : ContDiffAt ℝ 2 (line x y) t := by
  unfold line
  fun_prop

theorem line_bound {x y t c : ℝ} (ht : t ∈ Picard.I) (hc : 0 < c)
    (hx : x^4/c ≤ 1/7) (hy : y^4/c ≤ 1/7) : line x y t ^ 4/c ≤ 1/7 := by
  have hh : |line x y t| ≤ max |x| |y| := by
    unfold line
    have h₀ := sub_nonneg.mpr ht.2
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg h₀]
    have ha := mul_le_mul_of_nonneg_left (le_max_left |x| |y|) h₀
    have hb := mul_le_mul_of_nonneg_left (le_max_right |x| |y|) ht.1
    linarith
  have hg := pow_le_pow_left₀ (abs_nonneg _) hh 4
  have he := div_le_div_of_nonneg_right hg hc.le
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,(show Even 4 by decide).pow_abs,(show Even 4 by decide).pow_abs] at he
    exact he.trans hy
  rw [max_eq_left h,(show Even 4 by decide).pow_abs,(show Even 4 by decide).pow_abs] at he
  exact he.trans hx

def ref (x y : ℝ) : Node := (0,1,x,y)

def segment (x y : ℝ) (z : Node) : Param ℝ :=
  let v := line 1 z.2.1
  let r := line x z.2.2.1
  let R := line y z.2.2.2
  ⟨fun _ => 0,v,r,fun t => Branch.Y (k 1 r t) 0 (v t),
    R,fun t => Branch.Y (k 4 R t) 0 (v t)⟩

variable {x y : ℝ} (hx : Small 1 x) (hy : Small 4 y)
include hx hy

theorem near : ∀ᶠ z in 𝓝 (ref x y),
    0 < z.2.1 ∧ z.2.1 < 3/2 ∧ z.2.2.1^4/1 < 1/7 ∧ z.2.2.2^4/4 < 1/7 := by
  have hV : Continuous (fun z : Node => z.2.1) := by fun_prop
  have hr : Continuous (fun z : Node => z.2.2.1^4/1) := by fun_prop
  have hR : Continuous (fun z : Node => z.2.2.2^4/4) := by fun_prop
  refine (hV.continuousAt.eventually (lt_mem_nhds ?_)).and
    ((hV.continuousAt.eventually (gt_mem_nhds ?_)).and
      ((hr.continuousAt.eventually (gt_mem_nhds ?_)).and
      (hR.continuousAt.eventually (gt_mem_nhds ?_))))
  all_goals (simp only [ref]; linarith [hx.size,hy.size])

theorem nearby :
    ∀ᶠ z in 𝓝 (ref x y), z.1 = 0 → Connector [segment x y z] (ref x y) z := by
  filter_upwards [near hx hy] with z hz hu
  have h : (segment x y z).Negative := by
    intro t ht
    have hv : 0 < line 1 z.2.1 t ∧ line 1 z.2.1 t ≤ 3/2 := by
      have hn := mul_nonneg ht.1 hz.1.le
      have hp := mul_le_mul_of_nonneg_left hz.2.1.le ht.1
      unfold line
      constructor
      · rcases ht.2.eq_or_lt with he|he
        · rw [he]; simpa using hz.1
        linarith
      linarith [ht.2]
    have hv' := line_smooth 1 z.2.1 t
    have hl {c a b : ℝ} (ha : Small c a) (hb : b^4/c < 1/7) :
        let R := line a b
        let Y := fun s => Branch.Y (k c R s) 0 (line 1 z.2.1 s)
        ContDiffAt ℝ 2 Y t ∧ curve 0 (line 1 z.2.1 t) (Y t) (k c R t) ∧ Y t < 0 := by
      have hk : k c (line a b) t ≤ 1/7 :=
        line_bound ht ha.pos (by linarith [ha.size]) hb.le
      have hp : 0 < disc (k c (line a b) t) 0 (line 1 z.2.1 t) := by
        have hk' := mul_le_mul_of_nonneg_right hk hv.1.le
        simp only [disc,zero_pow (by decide : 4 ≠ 0),mul_zero,sub_zero]
        linarith [hv.2]
      have hs : ContDiffAt ℝ 2 (fun s => disc (k c (line a b) s) 0 (line 1 z.2.1 s)) t := by
        have hr := line_smooth a b t
        unfold disc k
        fun_prop
      exact ⟨(hs.sqrt hp.ne').neg,Y_curve hp,neg_neg_of_pos (Real.sqrt_pos.mpr hp)⟩
    obtain ⟨hr,hc,hn⟩ := hl hx hz.2.2.1
    obtain ⟨hR,hC,hN⟩ := hl hy hz.2.2.2
    have h₀ := hv.1
    exact ⟨⟨contDiffAt_const,hv',line_smooth _ _ _,hr,line_smooth _ _ _,hR,
      show 0 < line 1 z.2.1 t ^ 2 + (0:ℝ)^4 by positivity,hc,hC⟩,h₀,hn,hN⟩
  have he := Connector.one h
  have h₀ : (segment x y z).node 0 = ref x y := by simp [segment,node,ref,line]
  have h₁ : (segment x y z).node 1 = z := by
    rcases z with ⟨a,b,c,d⟩
    change a = 0 at hu
    subst a
    simp [segment,node,line]
  rwa [h₀,h₁] at he

end Param
end Stability.Period.Pull
