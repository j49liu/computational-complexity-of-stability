import Stability.Section07.HomGain

/-! The uniform bound applies to every accepted compact arc.
The two-sided bound on a single path uses only finiteness of
its own hit set. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross


variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}

namespace Marker
variable (m : Marker o)

theorem finite_of_witness_bound {C : ℝ}
    (hC : ∀ u, m.Witness e u → u ≤ C) : Set.Finite {k | Rates.Universal.U e k} := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (2*π))
  apply (Set.finite_Iic n).subset
  intro r hr
  obtain ⟨u,hu,hb⟩ := m.lower (e := e) (r := r) hr
  have hle := (le_div_iff₀ (by positivity : 0 < 2*π)).mpr (hb.trans (hC u hu))
  exact_mod_cast (show (r : ℝ) ≤ n by linarith)

theorem bounded_iff (e : ℕ) :
    (∃ C : ℝ, ∀ u, m.Gain e u → |u| ≤ C) ↔ Set.Finite {k | Rates.Universal.U e k} := by
  constructor
  · rintro ⟨C,hC⟩
    exact m.finite_of_witness_bound (C := C) fun u h => (le_abs_self u).trans (hC _ (m.gain h))
  rw [← o.bounded_iff e]
  rintro ⟨n,hn⟩
  exact ⟨_,fun _ hu => m.upper hu (r := n+1) (fun h => Nat.not_succ_le_self n (hn h))⟩

end Marker

theorem individual {θ : ℝ → ℝ}
    (finite : {t | ∃ k : ℤ, θ t = (k:ℝ)*(2*π)}.Finite)
    (hc : Continuous θ) :
    ∃ C : ℝ, ∀ a c : ℝ, |θ c - θ a| ≤ C := by
  let T := {t | ∃ k : ℤ, θ t = (k:ℝ)*(2*π)}
  let : Fintype T := finite.fintype
  let M := Fintype.card T
  have h {a c : ℝ} (ha : a ≤ c) : |θ c - θ a| ≤ (M+1:ℝ)*(2*π) := by
    apply phase_bound ha hc.continuousOn (by positivity)
    intro t ht he
    have hi : Function.Injective (fun i => (⟨t i,(he i).2⟩ : T)) :=
      fun _ _ eq => ht.injective (congrArg Subtype.val eq)
    have hb := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hb
    exact Nat.not_succ_le_self M hb
  refine ⟨(M+1:ℝ)*(2*π),fun a c => ?_⟩
  rcases le_total a c with ha|ha
  · exact h ha
  rw [abs_sub_comm]
  exact h ha


end Stability.Homogeneous
