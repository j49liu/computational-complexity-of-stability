import Stability.Section10.Weak

/-! # Analytic pullbacks from the field identity

The tangent identity suffices locally. In particular a linear change
of coordinates preserves the existence of a weak analytic Lyapunov
function even for a field with no global solutions. -/
noncomputable section
namespace Stability.Factor
open Filter Topology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {F : E → E} {G : H → H}

theorem pull_field_near (i : E → H) (hi : AnalyticAt ℝ i 0) (hz : i 0 = 0)
    (hn : ∀ᶠ x in 𝓝 0, x ≠ 0 → i x ≠ 0)
    (hd : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ i x)
    (h : ∀ᶠ x in 𝓝 0, fderiv ℝ i x (F x) = G (i x)) : Weak G → Weak F := by
  rintro ⟨V,ha,h₀,hV⟩
  have ht : Tendsto i (𝓝 0) (𝓝 0) := hz ▸ hi.continuousAt.tendsto
  refine ⟨V ∘ i,ha.comp_of_eq hi hz,by simp [hz,h₀],?_⟩
  filter_upwards [ht.eventually hV,ht.eventually ha.eventually_analyticAt,hn,hd,h]
    with x hp hv hne hdx hx
  intro hx'
  obtain ⟨hpos,hle⟩ := hp (hne hx')
  refine ⟨hpos,?_⟩
  rw [fderiv_comp x hv.differentiableAt hdx,ContinuousLinearMap.comp_apply,hx]
  exact hle

theorem pull_field [CompleteSpace H] (i : E → H) (hi : AnalyticAt ℝ i 0)
    (hz : i 0 = 0) (hn : ∀ x, x ≠ 0 → i x ≠ 0)
    (h : ∀ x, fderiv ℝ i x (F x) = G (i x)) : Weak G → Weak F :=
  pull_field_near i hi hz (Eventually.of_forall hn)
    (hi.eventually_analyticAt.mono fun _ hx => hx.differentiableAt) (Eventually.of_forall h)

theorem pull_linear (i : E →L[ℝ] H) (hn : Function.Injective i)
    (h : ∀ x, i (F x) = G (i x)) : Weak G → Weak F := by
  refine pull_field_near i (i.analyticAt _) (map_zero i)
    (Eventually.of_forall (fun x hx he => hx (hn (he.trans (map_zero i).symm))))
    (Eventually.of_forall fun x => i.differentiableAt) ?_
  exact Eventually.of_forall fun x => by rw [i.hasFDerivAt.fderiv,h]

theorem weak_linear (A : E ≃L[ℝ] H) (h : ∀ x, A (F x) = G (A x)) :
    Weak F ↔ Weak G := by
  refine ⟨pull_linear A.symm.toContinuousLinearMap A.symm.injective ?_,
    pull_linear A.toContinuousLinearMap A.injective h⟩
  intro y
  change A.symm (G y) = F (A.symm y)
  apply A.injective
  rw [A.apply_symm_apply,h,A.apply_symm_apply]

end Stability.Factor
