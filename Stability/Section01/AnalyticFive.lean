import Stability.Section01.AnalyticRestriction
import Stability.AppendixC.SlitExp
import Stability.AppendixC.SlitRay

/-! # The analytic part of Theorem 1.1 in dimensions at least five

Multiplication by a strictly positive exponential preserves both
attraction answers. The restriction to a real ray proves that the
resulting field cannot be polynomial on either answer. -/
namespace Stability
open Plane Pad Power Scalar Rates Nonexpansion

theorem Slit.nonpoly_family (n : ℕ) (hn : 3 ≤ n) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, ∃ F : Space n → Space n, Accepts (g e) F ∧
      ¬ PolynomialField F ∧ (ODE.LAS F ↔ Index.Cofinite e) ∧ (ODE.GAS F ↔ Index.Total e) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨_,F,hz,h₁,h₂,hi,hd⟩ := Slit.realization_data (K := 2) (by norm_num) 0 m
  have hz' (e) : ExpList.transform (F e) 0 = 0 := by simp [ExpList.transform,hz]
  obtain ⟨g,hg,ht⟩ := Slit.named_compile (F := fun e => ExpList.transform (F e)) hz'
    (fun i => (h₁ i).exp_first) (fun i => (h₂ i).exp_first) m
  refine ⟨g,hg,fun e => ⟨_,ht e,?_⟩⟩
  obtain ⟨C,H,hH,he⟩ := hd e
  have hs : ContDiff ℝ 1 (F e) := by
    rw [he]
    exact (Slit.Space.real_smooth _ hH).of_le (by simp)
  obtain ⟨_,ha,hb⟩ := ExpList.stability hs (hz e)
  refine ⟨?_,(Slit.extend_las _ m).trans (ha.trans
    ((Slit.extend_las _ m).symm.trans (hi e).las)),
    (Slit.extend_gas _ m).trans (hb.trans ((Slit.extend_gas _ m).symm.trans (hi e).gas))⟩
  rw [he]
  exact Slit.nonpoly C H m

theorem Slit.las_nonpoly (n : ℕ) (hn : 3 ≤ n) :
    CompleteOn SigmaThree (Nonpoly n) (Taylor.Holds (n := n) ODE.LAS) := by
  obtain ⟨g,hg,ht⟩ := Slit.nonpoly_family n hn
  obtain ⟨Q,hQ,hu⟩ := (Taylor.upper n).2.1
  refine ⟨⟨Q,hQ,fun i ⟨F,hF,_⟩ => hu i ⟨F,hF⟩⟩,
    hard_of_complete_index Index.cofinite_complete hg.to_comp (fun e => ?_)⟩
  obtain ⟨F,hF,hp,ha,_⟩ := ht e
  exact ⟨⟨F,hF,hp⟩,(Taylor.holds_iff hF ODE.LAS).trans ha⟩

/-- All three entire classifications, with and without polynomials,
and the two local classifications excluding polynomial germs. -/
theorem analytic_five_nonpoly (n : ℕ) (hn : 5 ≤ n) :
    TaylorResult (n-2) ∧ NonpolyResult (n-2) ∧ StrictNonpoly (n-2) := by
  obtain ⟨_,hh⟩ := lyapunov_stability 0
  have hl : CompleteOn PiThree (Nonpoly (n-2)) (Taylor.Holds (n := n-2) ODE.LS) := by
    rw [show n-2 = (n-4)+2 by omega]
    exact (hh _).nonpoly
  have h : NonpolyResult (n-2) :=
    ⟨hl,Slit.las_nonpoly _ (by omega),nonpoly_gas_complete _⟩
  exact ⟨(analytic_five n hn).1,h,h.strict⟩

end Stability
