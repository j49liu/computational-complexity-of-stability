import Stability.Section10.CubicWeightBasic
import Stability.Section10.CubicObstructionLocal
import Stability.Section10.MomentOrbits

/-! # Pulling analytic Lyapunov functions back along invariant maps

Both Lie derivatives are computed on a single forward orbit. This
uses a right derivative at time zero and requires no flow for
negative time. -/
noncomputable section
namespace Stability.Factor
open Plane Filter Topology Set

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Weak (F : E → E) : Prop :=
  ∃ V : E → ℝ, AnalyticAt ℝ V 0 ∧ V 0 = 0 ∧
    ∀ᶠ x in 𝓝 (0 : E), x ≠ 0 → 0 < V x ∧ fderiv ℝ V x (F x) ≤ 0

open PlanarHgas.CubicObstruction in
theorem cubic_field : fieldValue = Cubic.G := by
  funext z
  rw [fieldValue,Cubic.G,evalAt_field₁,evalAt_field₂]

open PlanarHgas.CubicObstruction in
theorem no_cubic : ¬ Weak Cubic.G := by
  rintro ⟨V,ha,hz,h⟩
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp h
  have hs (z : Point) (hp : 0 < euclideanNorm z) (hr : euclideanNorm z < ρ) :
      0 < V z ∧ fderiv ℝ V z (Cubic.G z) ≤ 0 := by
    have hl : ‖z‖ ≤ euclideanNorm z :=
      (Real.le_sqrt (norm_nonneg z) (Cubic.radiusSq_nonneg z)).mpr (Cubic.norm_sq_le z)
    exact hb (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hl.trans_lt hr))
      ((euclideanNorm_pos_iff z).mp hp)
  apply no_localAnalyticLyapunov V ρ
  refine ⟨ha,hz,hρ,fun z hp hr => (hs z hp hr).1,fun z hp hr => ?_⟩
  rw [functionLieDerivative,cubic_field]
  exact (hs z hp hr).2

private theorem along {F : E → E} {V : E → ℝ} {x : E} {γ : ℝ → E}
    (hg : ODE.Solves F x γ) (hd : DifferentiableAt ℝ V x) :
    derivWithin (V ∘ γ) (Ici 0) 0 = fderiv ℝ V x (F x) := by
  obtain ⟨rfl,hg⟩ := hg
  exact (hd.hasFDerivAt.comp_hasDerivWithinAt 0
    (hg 0 self_mem_Ici)).derivWithin (uniqueDiffWithinAt_Ici 0)

theorem pull {F : E → E} {G : H → H} (i : E → H)
    (hi : AnalyticAt ℝ i 0) (hz : i 0 = 0) (hn : ∀ x, x ≠ 0 → i x ≠ 0)
    (hs : ∀ x, ∃ γ, ODE.Solves F x γ ∧ ODE.Solves G (i x) (i ∘ γ)) :
    Weak G → Weak F := by
  rintro ⟨V,ha,h₀,hV⟩
  have hA := ha.comp_of_eq hi hz
  have ht : Tendsto i (𝓝 0) (𝓝 0) := hz ▸ hi.continuousAt.tendsto
  refine ⟨V ∘ i,hA,by simp [hz,h₀],?_⟩
  filter_upwards [ht.eventually hV,ht.eventually ha.eventually_analyticAt,
    hA.eventually_analyticAt] with x hp hv hg
  intro hx
  obtain ⟨γ,hγ,hγ'⟩ := hs x
  obtain ⟨hpos,hle⟩ := hp (hn x hx)
  refine ⟨hpos,?_⟩
  rw [← along hγ hg.differentiableAt,Function.comp_assoc,along hγ' hv.differentiableAt]
  exact hle

theorem graph_analytic {ι : Type} [Fintype ι] [DecidableEq ι] (D : ℕ) :
    AnalyticAt ℝ (Moments.graph (ι := ι) D) 0 := by
  have h (s : Multiset ι) : AnalyticAt ℝ (fun x : ι → ℝ => (s.map x).prod) 0 := by
    induction s using Multiset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜 := ℝ) (v := (1 : ℝ)) (x := (0 : ι → ℝ)))
    | cons i s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).mul ih
  exact analyticAt_pi_iff.mpr fun a => h a.val.index

end Stability.Factor
