import Stability.Section07.HomSeparation
import Stability.Section07.HomClassification

/-! Polynomial separation for the static inspection. The only
remaining hypotheses concern the unweighted chart, the polynomial
marker, and the geometry of its disk and inspection section. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Radial.Lift.Sensor Scalar Numeric Filter Topology
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {q : ℕ → QCode}

namespace Section
variable (s : Section m q)

theorem inspection (s : Section m q) : Nonempty (InspectionData m q) := by
  obtain ⟨S,hk,hr⟩ := Separation.separate s.compact_keep s.closed_reject s.disjoint
  have he (e : ℕ) (z : U) :
      test s.Dp s.Yp S (val (q e)) z (val (q e)) = Separation.eval (s.reading e z) S := by
    unfold test sensor
    rw [s.read,s.height,s.parameter]
    rfl
  refine ⟨⟨s.code,fun e => (s.parameter e).symm ▸ s.pos e,s.probe,s.base,s.mark,s.Dp,s.Yp,S,
    fun e z h => ?_,fun e z h => ?_,fun e γ c h t ht => ?_⟩⟩
  · rw [he]
    exact zero_lt_one.trans_le (hk _ (.inr ⟨(z,Z (o.a e) (o.readout z) (s.Y z)),
      ⟨s.ray _ h,cube (s.pos e) _ _⟩,rfl⟩))
  · rw [he] at h
    have hn : s.reading e z ∉ s.reject := fun hh => by linarith [hr _ hh]
    refine ⟨Classical.byContradiction fun hz => hn (.inl hz),fun x hx hz => ?_⟩
    have ha : z ∈ s.A := hz.symm ▸ s.includes hx
    have hj : Z₃ (s.reading e z) = 0 := by
      change s.Y z ^ 2 / (o.a e ^ 2 + s.Y z ^ 2) = 0
      rw [s.middle.plane _ ha]
      simp
    apply (index_iff z (s.pos e) _ (s.Y z)).mp
    exact Classical.byContradiction fun hbad => hn (.inr ⟨⟨ha,hj⟩,hbad⟩)
  rw [he]
  exact zero_lt_one.trans_le (hk _ (.inl (subset_closure ⟨e,γ,c,t,h,ht,rfl⟩)))

theorem homogeneous_ls (s : Section m q) :
    ∃ d₀, ∀ n ≥ 2, ∀ D ≥ d₀, AnnularReduction n D ∧
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n D i ∧ Homogeneous D (Poly.field n i))
        (fun i => Plane.ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n D i ∧ Homogeneous D (Poly.field n i) ∧
          NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
        (fun i => Plane.ODE.LS (Poly.field n i)) :=
  s.inspection.some.classification

end Section

end Stability.Homogeneous

