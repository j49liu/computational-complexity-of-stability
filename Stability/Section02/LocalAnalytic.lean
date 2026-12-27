import Stability.Section02.LocalComplex
import Stability.Section02.LocalDomain

/-! # Holomorphic extensions and real analyticity

The power series defines a canonical holomorphic vector field on the
complex polydisc. Its restriction agrees with every realization of the
name. No behavior of the realization on the boundary is used. -/
noncomputable section
namespace Stability.Complexification
open Plane Pad Power LocalTaylor Filter Topology
variable {n e : ℕ} {A : Multi n → Space n} {F : Space n → Space n}
    {R : ℝ} {p : Program n}

theorem majorant {r : ℝ} (hr : 0 ≤ r)
    (h : HasSum (fun k => monomial (sep n (fun _ => r)) k • A k)
      (F (sep n (fun _ => r)))) :
    Summable (fun k => r^degree k * ‖A k‖) := by
  apply h.summable.norm.congr
  intro k
  rw [norm_smul,mono_vec,LinearIsometryEquiv.symm_apply_apply,Finset.prod_pow_eq_pow_sum,
    ← degree_vec,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)]

theorem local_analytic
    (h : ∀ x, ‖x‖ < R → HasSum (fun k => monomial x k • A k) (F x)) :
    AnalyticOnNhd ℂ (value A) (Metric.ball 0 R) ∧
    (∀ x, ‖x‖ < R → value A (embed n x) = embed n (F x)) ∧
    AnalyticOnNhd ℝ F (Metric.ball 0 R) := by
  have hc : AnalyticOnNhd ℂ (value A) (Metric.ball 0 R) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨r,hr,hr'⟩ := exists_between hz
    have hp := (norm_nonneg _).trans hr.le
    have hx : ‖sep n (fun _ => r)‖ < R := by
      rw [LinearIsometryEquiv.norm_map]
      exact ((pi_norm_const_le r).trans_eq (Real.norm_of_nonneg hp)).trans_lt hr'
    exact analyticAt (majorant hp (h _ hx)) hr
  have he (x : Space n) (hx : ‖x‖ < R) := restrict (h x hx)
  refine ⟨hc,he,fun x hx => ?_⟩
  have hz : embed n x ∈ Metric.ball 0 R := by simpa only [mem_ball_zero_iff,embed_norm] using hx
  have ha : AnalyticAt ℝ (value A) (embed n x) := (hc _ hz).restrictScalars
  have hb := ((realPart n).analyticAt _).comp (ha.comp ((embed n).analyticAt x))
  refine hb.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  simp only [Function.comp_apply,he _ (mem_ball_zero_iff.mp hy),realPart_embed]

theorem entire_analytic
    (h : ∀ x, HasSum (fun k => monomial x k • A k) (F x)) :
    AnalyticOnNhd ℂ (value A) Set.univ ∧
    (∀ x, value A (embed n x) = embed n (F x)) ∧
    AnalyticOnNhd ℝ F Set.univ := by
  have hl (R : ℝ) := local_analytic (R := R) (fun x _ => h x)
  exact ⟨fun z _ => (hl _).1 z (mem_ball_zero_iff.mpr (lt_add_one _)),
    fun x => restrict (h x),
    fun x _ => (hl _).2.2 x (mem_ball_zero_iff.mpr (lt_add_one _))⟩

end Stability.Complexification

namespace Stability.StrictTaylor
open Plane Pad Power LocalTaylor Complexification

variable {n e : ℕ} {F : Space n → Space n}

theorem Accepts.analytic (h : Accepts e F) :
    AnalyticOnNhd ℝ F (Metric.ball 0 (radius e)) ∧
    ∃ H : V n → V n, AnalyticOnNhd ℂ H (Metric.ball 0 (radius e)) ∧
      ∀ x, ‖x‖ < radius e → H (embed n x) = embed n (F x) := by
  obtain ⟨_,hA⟩ := h.2
  obtain ⟨hc,he,hr⟩ := local_analytic hA.represents
  exact ⟨hr,_,hc,he⟩

theorem Entire.analytic (h : Entire e F) :
    AnalyticOnNhd ℝ F Set.univ ∧
    ∃ H : V n → V n, AnalyticOnNhd ℂ H Set.univ ∧
      ∀ x, H (embed n x) = embed n (F x) := by
  obtain ⟨_,hA⟩ := h.2
  obtain ⟨hc,he,hr⟩ := entire_analytic hA.represents
  exact ⟨hr,_,hc,he⟩

end Stability.StrictTaylor
