import Stability.Section10.CubicArcs
import Stability.Section10.WeakTransfer

/-! # The fixed nine-dimensional factor in Corollary 10.3

The inward estimate for this example is in terms of H. It gives
bounds for the centered flow before applying the general theorem
on limit sets. -/
noncomputable section
namespace Stability.Cubic
open Plane Set Filter Topology Moments Moments.Polynomial DegreePad

open Factor (Weak)

theorem uniform_center : Uniform central := by
  intro M
  obtain ⟨B,hB⟩ := arc_bound (max M 0) (le_max_right _ _)
  have hl : ContDiff ℝ 1 central := diagonal_smooth row
  have hz : central 0 = 0 := diagonal_zero row_degree row_zero
  let F := LocalFlow.evolution hl hz
  have hr : ODE.Realizes F central := LocalFlow.realizes hl hz
  refine ⟨B,fun p hp => ?_⟩
  have hb : ∀ t, 0 ≤ t → F.live p t → ‖F.run p t‖ ≤ B := by
    intro t ht ht'
    obtain ⟨γ,hγ⟩ := (show LocalFlow.Live central p t from ht')
    change ‖LocalFlow.run central p t‖ ≤ B
    rw [hγ.value hl.locallyLipschitz]
    exact hB p (hp.trans (le_max_left _ _)) t ht γ hγ
  have ha := F.continuation p B hb
  refine ⟨⟨_,hr.solve p ha⟩,fun γ hγ t ht => ?_⟩
  rw [← (hr.maximal p γ hγ t ht).2]
  exact hb t ht (ha t ht)

theorem uniform_raw : Uniform raw := by
  change Uniform (evaluated 3 row)
  rw [evaluated_eq]
  have h : Preserves (field (D := 3) (value row)) central :=
    Preserves.homeomorph (change (by decide : 1 ≤ 3)) (pack_zero (by decide))
      (fun _ _ h => pack_solves (by decide) h) (fun _ _ h => unpack_solves (by decide) h)
  exact h.bounded uniform_center

theorem original_exists (x : Point) : ∃ v, ODE.Solves (original row) x v := by
  obtain ⟨_,h⟩ := uniform_center ‖(x,(0 : Higher (Fin 2) 3 → ℝ))‖
  obtain ⟨⟨v,hv⟩,_⟩ := h _ le_rfl
  exact ⟨_,(centered row_degree).restrict x v hv⟩

theorem gas_raw : ODE.GAS raw := by
  obtain ⟨_,_,he⟩ := energy
  obtain ⟨A⟩ := cutoff row_degree row_zero row_flat
  refine (gas_iff (by decide : 2 ≤ 3) row_degree A ?_).mpr (he.gas original_exists)
  intro p
  obtain ⟨B,hB⟩ := uniform_center ‖p‖
  obtain ⟨⟨γ,hγ⟩,hb⟩ := hB p le_rfl
  exact ⟨γ,B,hγ,hb γ hγ⟩

theorem trivial_raw : Trivial raw := by
  obtain ⟨_,_,he⟩ := energy
  have h := lift_of_formula (by decide : 2 ≤ 3) row_degree row_zero row_flat
    (ContinuousLinearEquiv.refl ℝ Raw) (G := raw) (fun _ => rfl)
  exact h.no_returns he.trivial

theorem no_raw : ¬ Weak raw := by
  have h : ¬ Weak (original row) := by rw [row_original]; exact Factor.no_cubic
  intro hw
  refine h (Factor.pull (graph 3) (Factor.graph_analytic _) graph_zero ?_ ?_ hw)
  · intro x hx he
    apply hx
    rw [← base_graph (by decide : 2 ≤ 3) x,he]
    funext i
    simp [base,extend]
  intro x
  obtain ⟨v,hv⟩ := original_exists x
  exact ⟨v,hv,graph_solves (by decide) row_degree hv⟩

theorem fixed_factor :
    ∃ j, Stability.Poly.Domain 7 2 j ∧ ODE.GAS (Stability.Poly.field 7 j) ∧
      Uniform (Stability.Poly.field 7 j) ∧ Trivial (Stability.Poly.field 7 j) ∧
      ¬ Weak (Stability.Poly.field 7 j) := by
  obtain ⟨j,u,hj,h⟩ := quadratic_code
  have t := Preserves.linear u h
  exact ⟨j,hj,t.gas.mpr gas_raw,t.bounded uniform_raw,t.periodic trivial_raw,
    fun w => no_raw ((Factor.weak_linear u h).mp w)⟩

end Stability.Cubic
