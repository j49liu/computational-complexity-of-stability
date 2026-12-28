import Stability.AppendixD.Geometry.Axes
import Stability.AppendixD.Geometry.Cone

/-!
# Passing from interior estimates to all forward solutions

The exceptional cone has measure zero. On it the conserved squared norm
gives forward continuation. On both axes there is an explicit solution.
-/
noncomputable section
namespace Stability.Isolation
open Plane LocalFlow MeasureTheory Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bound may depend on the initial state. -/
def BoundedSolutions (F : E → E) : Prop :=
  ∀ x, (∃ γ, ODE.Solves F x γ) ∧
    ∃ B : ℝ, ∀ γ, ODE.Solves F x γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ B

/-- Each neighborhood contains a whole nonconstant periodic orbit. -/
def PeriodicNear (F : E → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (F (γ t)) t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, ‖γ t‖ < ε

theorem bounded_basin {F : E → E} (hf : LocallyLipschitz F) {x : E} (h : ODE.Basin F x) :
    (∃ γ, ODE.Solves F x γ) ∧
    ∃ B : ℝ, ∀ γ, ODE.Solves F x γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ B := by
  obtain ⟨γ,hγ,ht⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.norm.eventually
    (gt_mem_nhds (by simp : ‖(0 : E)‖ < 1)))
  have hc : ContinuousOn γ (Icc 0 T) := hγ.2.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  refine ⟨⟨_,hγ⟩,max B 1,fun η hη t h => ?_⟩
  rw [hη.unique hγ hf (show t ∈ Ici 0 from h)]
  rcases le_total t T with h'|h'
  · exact le_max_of_le_left (hB _ ⟨t,⟨h,h'⟩,rfl⟩)
  exact le_max_of_le_right (hT t h').le

namespace Geometry.Model

variable {m : Model} {x : State}

theorem cone_solution (r : m.Regular) (hf : LocallyLipschitz m.field) (hs : s m.c x = 0) :
    (∃ γ, ODE.Solves m.field x γ) ∧
    ∀ γ, ODE.Solves m.field x γ → ∀ t, 0 ≤ t → X (γ t) = X x := by
  have hx (u : ℝ) (hu : 0 ≤ u) (hl : Live m.field x u) : X (run m.field x u) = X x := by
    obtain ⟨γ,h⟩ := hl
    rw [h.value hf]
    exact cone_radius r hf h hu hs
  have h := (evolution_lip hf m.field_zero).continuation x (Real.sqrt (X x))
    (fun u hu hl => Real.le_sqrt_of_sq_le ((norm_sq _).trans_eq (hx u hu hl)))
  refine ⟨⟨_,(realizes_lip hf m.field_zero).solve x h⟩,fun γ hγ t ht => ?_⟩
  rw [← agrees_on_lip hf hγ ht (h t ht)]
  exact hx t ht (h t ht)

/-- It suffices to prove attraction for the single open range of clock parameters. -/
theorem long_time_of_interior (r : m.Regular) (hf : LocallyLipschitz m.field)
    (hi : ∀ x : State, 0 < s m.c x → s m.c x < m.c → ODE.Basin m.field x) :
    BoundedSolutions m.field ∧ ∀ᵐ x : State, ODE.Basin m.field x := by
  have hb (x : State) (h : (Z x = 0 ∨ W x = 0) ∨ (0 < s m.c x ∧ s m.c x < m.c)) :
      ODE.Basin m.field x :=
    h.elim (axis_basin r) (fun hs => hi x hs.1 hs.2)
  refine ⟨fun x => ?_, (ae_interior r.pos).mono hb⟩
  by_cases hs : s m.c x = 0
  · obtain ⟨h,hb'⟩ := cone_solution r hf hs
    exact ⟨h,Real.sqrt (X x),fun γ hγ t ht =>
      Real.le_sqrt_of_sq_le ((norm_sq _).trans_eq (hb' _ hγ _ ht))⟩
  apply bounded_basin hf (hb x _)
  by_cases h : Z x = 0 ∨ W x = 0
  · exact Or.inl h
  push Not at h
  exact Or.inr ⟨lt_of_le_of_ne (mul_nonneg r.pos.le (sq_nonneg _)) (Ne.symm hs),
    s_lt r.pos ((Z_nonneg x).lt_of_ne h.1.symm) ((W_nonneg x).lt_of_ne h.2.symm)⟩

/-- A uniform bound on amplification of squared radius in the interior
gives stability in the sup norm used by the polynomial decoder. -/
theorem ls_of_gain (r : m.Regular) (hf : LocallyLipschitz m.field)
    (hb : BoundedSolutions m.field) {K : ℝ} (hk : 1 ≤ K)
    (hi : ∀ x : State, 0 < s m.c x → s m.c x < m.c →
      ∀ γ, ODE.Solves m.field x γ → ∀ t, 0 ≤ t → X (γ t) ≤ K*X x) : ODE.LS m.field := by
  intro ε hε
  have hk' : 0 < K := by linarith
  refine ⟨ε / (2*Real.sqrt K),by positivity,fun x hx =>
    ⟨(hb x).1,fun γ hγ t ht => ?_⟩⟩
  have hu : X (γ t) ≤ K*X x := by
    by_cases hs : s m.c x = 0
    · rw [(cone_solution r hf hs).2 _ hγ t ht]
      exact le_mul_of_one_le_left (X_nonneg _) hk
    by_cases h : Z x = 0 ∨ W x = 0
    · obtain ⟨η,hη,ha,_⟩ := axis_solution r h
      obtain ⟨u,hu,he⟩ := ha _ ht
      rw [hγ.unique hη hf (show t ∈ Ici 0 from ht),he,X_smul]
      have hu' : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
      exact mul_le_mul_of_nonneg_right (hu'.trans hk) (X_nonneg _)
    push Not at h
    exact hi x (lt_of_le_of_ne (mul_nonneg r.pos.le (sq_nonneg _)) (Ne.symm hs))
      (s_lt r.pos ((Z_nonneg x).lt_of_ne h.1.symm) ((W_nonneg x).lt_of_ne h.2.symm)) _ hγ _ ht
  have he := (lt_div_iff₀ (by positivity : 0 < 2*Real.sqrt K)).mp hx
  have hs := pow_lt_pow_left₀ he (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow,mul_pow,Real.sq_sqrt hk'.le] at hs
  have hlt := (norm_sq (γ t)).trans (hu.trans (mul_le_mul_of_nonneg_left (X_le x) hk'.le))
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

end Geometry.Model
end Stability.Isolation
