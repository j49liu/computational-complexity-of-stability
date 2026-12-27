import Stability.Section05.PeriodRealization

/-! # Inspection by retraction to the plane u = 0

On the negative sheets, decreasing |u| can only increase the
radicands. This gives an explicit homotopy to the inspection plane
that fixes both endpoints. It works throughout V > 0, Y₁,Y₂ < 0. -/
noncomputable section
namespace Stability.Period.Pull.Param
open Branch Set Real

def Negative (p : Param ℝ) := ∀ t ∈ Picard.I,
  p.Valid 2 t ∧ 0 < p.V t ∧ p.y t < 0 ∧ p.Y t < 0

def shrink (p : Param ℝ) (z : Sq) := (1-z.1)*p.u z.2

def retract (p : Param ℝ) : Param Sq :=
  ⟨shrink p,fun z => p.V z.2,fun z => p.r z.2,
    fun z => Branch.Y (k 1 p.r z.2) (shrink p z) (p.V z.2),
    fun z => p.R z.2,fun z => Branch.Y (k 4 p.R z.2) (shrink p z) (p.V z.2)⟩

private theorem disc_pos {u V y k s : ℝ} (hs : s ∈ Picard.I)
    (hc : curve u V y k) (hy : y < 0) :
    0 < disc k ((1-s)*u) V := by
  have he : (1-s)^4 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1)
  have hh : ((1-s)*u)^4 ≤ u^4 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (by positivity) he
  have ht : 0 < y^2 := sq_pos_of_ne_zero hy.ne
  rw [hc] at ht
  unfold disc
  exact ht.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hh (by positivity)) _)

variable {p : Param ℝ} (h : Negative p)

theorem Negative.strip (h : Negative p) : p.retract.strip := by
  intro z hz
  obtain ⟨hp,hv,hy,hY⟩ := h z.2 hz.2
  have hu : ContDiffAt ℝ 2 (shrink p) z :=
    (contDiffAt_const.sub contDiffAt_fst).mul (hp.u.comp z contDiffAt_snd)
  have hV := hp.V.comp z (f := Prod.snd) contDiffAt_snd
  have hr := hp.r.comp z (f := Prod.snd) contDiffAt_snd
  have hR := hp.R.comp z (f := Prod.snd) contDiffAt_snd
  have h₁ := disc_pos hz.1 hp.one hy
  have h₂ := disc_pos hz.1 hp.four hY
  have hl {c : ℝ} {r : ℝ → ℝ} (hr : ContDiffAt ℝ 2 r z.2)
      (ha : 0 < disc (k c r z.2) (shrink p z) (p.V z.2)) :
      ContDiffAt ℝ 2 (fun x : Sq => Branch.Y (k c r x.2) (shrink p x) (p.V x.2)) z := by
    have hh : ContDiffAt ℝ 2 (fun x : Sq =>
        disc (k c r x.2) (shrink p x) (p.V x.2)) z := by
      have hV : ContDiffAt ℝ 2 (fun x : Sq => p.V x.2) z := hV
      have hr' : ContDiffAt ℝ 2 (fun x : Sq => r x.2) z := hr.comp z contDiffAt_snd
      unfold disc k
      fun_prop
    exact (hh.sqrt ha.ne').neg
  exact ⟨hu,hV,hr,hl hp.r h₁,hR,hl hp.R h₂,
    show 0 < p.V z.2 ^ 2 + shrink p z ^ 4 by positivity,Y_curve h₁,Y_curve h₂⟩

theorem Negative.original (h : Negative p) : Same p (p.retract.slice 0) := by
  have he {u V y k : ℝ} (hc : curve u V y k) (hy : y < 0) :
      y = Branch.Y k u V := by
    rw [Branch.Y,show disc k u V = y^2 from Eq.symm hc,Real.sqrt_sq_eq_abs,abs_of_neg hy,neg_neg]
  constructor <;> intro t ht <;> obtain ⟨hp,hv,hy,hY⟩ := h t ht <;>
    simp only [slice,comp,retract,Function.comp_apply,shrink,sub_zero,one_mul]
  · exact he hp.one hy
  · exact he hp.four hY

theorem retract_still {t : ℝ} (ht : p.u t = 0) : (p.retract.track t).Still := by
  intro s _
  simp [track,comp,retract,shrink,ht]

theorem Negative.path (h : Negative p) : p.path := fun t ht =>
  (h t ht).1.weaken (by norm_num)

theorem Negative.deform (h : Negative p) (hu : p.u 0 = 0) (hu' : p.u 1 = 0) :
    Deform [p] [p.retract.slice 1] :=
  .trans (.equal h.path (h.strip.slice (left_mem_Icc.mpr zero_le_one)) h.original)
    (.film (.one h.strip) (retract_still hu) (retract_still hu'))

theorem Negative.inspection (h : Negative p) (hu : p.u 0 = 0) (hu' : p.u 1 = 0)
    (hv : p.V 0 = 1) (a : Actions) (l r : ℝ) {z : ℝ × ℝ}
    (hc : Law.Carries (p.law 1) (a.code l r) z) :
    z.2 = a.kappa * (p.V 1)^(1/4:ℝ) * (r-l) := by
  have ht := ((h.deform hu hu').invariant (a.code l r) z).mp
    (show travel [p] (a.code l r) z from ⟨z,hc,rfl⟩)
  have he : Law.Carries ((p.retract.slice 1).law 1) (a.code l r) z := by
    simpa [travel,Law.Piecewise] using ht
  exact Param.inspection (h.strip.slice (right_mem_Icc.mpr zero_le_one))
    (fun _ _ => by simp [slice,comp,retract,shrink]) (fun t ht => (h t ht).2.1)
    hv a l r he

end Stability.Period.Pull.Param
