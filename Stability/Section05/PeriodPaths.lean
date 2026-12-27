import Stability.Section05.PeriodAffineMatrix

/-! # Transport on compact parameter intervals

Every piece uses [0,1] as parameter. The path may hit either cut,
or pass through an ordinate zero, at arbitrary times. -/
noncomputable section
namespace Stability.Period.Pull
open Set Filter Topology Extension

namespace Param
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Param E} {z : E} {n : WithTop ℕ∞}

theorem Valid.weaken (p : F.Valid n z) (hn : 1 ≤ n) : F.Valid 1 z :=
  ⟨p.u.of_le hn,p.V.of_le hn,p.r.of_le hn,p.y.of_le hn,p.R.of_le hn,p.Y.of_le hn,
    p.pos,p.one,p.four⟩

theorem regular_along {p : ℝ → E} (hp : Continuous p)
    (h : ∀ t ∈ Picard.I, F.Valid 1 (p t)) (v : E) :
    Law.Regular (fun t => F.law v (p t)) := by
  have base (t) (ht : t ∈ Picard.I) :
      ContinuousAt (a F.u F.V v) (p t) ∧ ContinuousAt (b F.u F.V v) (p t) ∧
      ContinuousAt (m F.u F.V v) (p t) ∧
      ContinuousAt (P 1 F.u F.V F.r F.y v) (p t) ∧
      ContinuousAt (P 4 F.u F.V F.R F.Y v) (p t) ∧
      ContinuousAt (Q 1 F.u F.V F.r F.y v) (p t) ∧
      ContinuousAt (Q 4 F.u F.V F.R F.Y v) (p t) := by
    have H := h t ht
    have hc {f : E → ℝ} (hf : ContDiffAt ℝ 1 f (p t)) :
        ContinuousAt (D v f) (p t) :=
      (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have hu := H.u.continuousAt
    have hV := H.V.continuousAt
    have du := hc H.u
    have dV := hc H.V
    have hh : ContinuousAt (Pull.h F.u F.V v) (p t) := by
      unfold Pull.h Extension.H
      fun_prop (disch := exact H.pos.ne')
    have hb : ContinuousAt (b F.u F.V v) (p t) := by
      unfold b beta
      fun_prop (disch := exact H.pos.ne')
    have aux {r y : E → ℝ} {c : ℝ} (hr : ContDiffAt ℝ 1 r (p t))
        (hy : ContDiffAt ℝ 1 y (p t)) (h₀ : curve (F.u (p t)) (F.V (p t))
          (y (p t)) (k c r (p t))) :
        ContinuousAt (P c F.u F.V r y v) (p t) ∧ ContinuousAt (Q c F.u F.V r y v) (p t) := by
      have cr := hr.continuousAt
      have cy := hy.continuousAt
      have dr := hc hr
      have dy := hc hy
      have ck : ContinuousAt (k c r) (p t) := by unfold k; fun_prop
      have ca : ContinuousAt (fun x => A (k c r x) (F.V x)) (p t) := by unfold A; fun_prop
      have cp : ContinuousAt (P c F.u F.V r y v) (p t) := by
        change ContinuousAt (fun x =>
          (r x * D v y x - 4 * y x * D v r x - r x * y x * Pull.h F.u F.V v x) /
            A (k c r x) (F.V x)) (p t)
        fun_prop (disch := exact A_ne h₀ H.pos)
      refine ⟨cp,?_⟩
      change ContinuousAt (fun x => k c r x * F.u x ^ 3 * P c F.u F.V r y v x +
        r x * F.u x ^ 2 * y x * b F.u F.V v x) (p t)
      fun_prop
    obtain ⟨h₁,h₂⟩ := aux H.r H.y H.one
    obtain ⟨h₃,h₄⟩ := aux H.R H.Y H.four
    exact ⟨(continuousAt_const.mul hh).div_const _,hb,((hu.pow 2).mul hb).div_const _,
      h₁,h₃,h₂,h₄⟩
  constructor <;> intro t ht <;> obtain ⟨ha,hb,hc,h₁,h₂,h₃,h₄⟩ := base t ht
  · exact (ha.comp hp.continuousAt).continuousWithinAt
  · exact (hb.comp hp.continuousAt).continuousWithinAt
  · exact (hc.comp hp.continuousAt).continuousWithinAt
  · exact ((h₁.add h₂).comp hp.continuousAt).continuousWithinAt
  exact ((h₃.add h₄).comp hp.continuousAt).continuousWithinAt

def comp (F : Param E) (p : ℝ → E) : Param ℝ :=
  ⟨F.u ∘ p,F.V ∘ p,F.r ∘ p,F.y ∘ p,F.R ∘ p,F.Y ∘ p⟩

theorem Valid.comp {p : ℝ → E} {t : ℝ} (h : F.Valid n (p t))
    (hp : ContDiffAt ℝ n p t) : (F.comp p).Valid n t :=
  ⟨h.u.comp _ hp,h.V.comp _ hp,h.r.comp _ hp,h.y.comp _ hp,
    h.R.comp _ hp,h.Y.comp _ hp,h.pos,h.one,h.four⟩

def path (F : Param ℝ) : Prop := ∀ t ∈ Picard.I, F.Valid 1 t

theorem regular {F : Param ℝ} (h : F.path) : Law.Regular (F.law 1) :=
  regular_along (p := id) continuous_id h 1

theorem law_comp {p : ℝ → E} {t : ℝ} {v : E}
    (h : F.Valid 1 (p t)) (hp : HasDerivAt p v t) :
    (F.comp p).law 1 t = F.law v (p t) := by
  have he {f : E → ℝ} (hf : ContDiffAt ℝ 1 f (p t)) :
      D 1 (f ∘ p) t = D v f (p t) :=
    ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hp).deriv
  simp only [law,comp,a,m,b,Pull.h,P,Q,k,Function.comp_apply,
    he h.u,he h.V,he h.r,he h.y,he h.R,he h.Y]

theorem piecewise_affine (L : List (Param ℝ)) (h : ∀ F ∈ L, F.path) :
    ∃ U : Arrow, Function.Bijective U.act ∧
      ∀ u v, Law.Piecewise (L.map (fun F => F.law 1)) u v ↔ v = U.act u := by
  apply Law.piecewise_affine
  intro T ht
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp ht
  exact regular (h _ hF)

end Param
end Stability.Period.Pull
