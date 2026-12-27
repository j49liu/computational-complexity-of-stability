import Stability.Section07.HomDecision
import Stability.Section07.HomExtendDamped
import Stability.Section07.HomBudget
import Stability.Section07.ChartChain

/-! The two implications use the same code and the same value of
the damping coefficient. Its computation only uses the time to print
the table on input zero. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Radial Radial.Lift Scalar Numeric Plane Sensor
open Filter Topology
open Period.Routing.Chart (probe_field probe_q read_promote)
variable {K : ℝ} {P : Radial.Lift.Chart} {F : Constants K} {e n J l : ℕ}
  {v : ℝ → U} {r : ℚ} {S Ψ : Test} {A : Lift.Polynomial}
  {M B : ℝ} {hr : 0 < (r:ℝ)} {hw : F.w = 2*π*(r:ℝ)}

theorem attraction_family (P : Lift.Chart) (hr : 0 < (r:ℝ)) (hw : F.w = 2*π*(r:ℝ))
    (hc : Computable (fun e => F.T e 0)) (hs : P.Sound F) (ha : P.Arcs F) :
    ∀ᶠ l : ℕ in atTop, EscapeReduction 2 (2*(l+1)+1) HaltsZero := by
  let Z := P.site F r hr hw
  obtain ⟨S,Ψ,hp⟩ := Z.R.polynomial_tests Z.D Z.Y
  obtain ⟨J,A,hA⟩ := static_weight Z S
  obtain ⟨M,hM,hm⟩ := P.uniform
  obtain ⟨C,hC,p,hv⟩ := ha.supplies
  filter_upwards [Input.family P F A] with l hl
  obtain ⟨δ,hδ,ht⟩ := time_budget F hc hC hM p l J
  obtain ⟨g,hg,hd⟩ := hl δ hδ (fun e => (ht e).1)
  apply EscapeReduction.of_damped hg (fun e => (hd e).2)
  · exact fun e he => hA.gas hp (hd e).2 hs he
  intro e he
  obtain ⟨v,h⟩ := hv e 0 he
  obtain ⟨T,heq,hT⟩ := (ht e).2
  exact hA.escape hp (hd e).2 hm hM h heq hT


end Stability.Homogeneous

