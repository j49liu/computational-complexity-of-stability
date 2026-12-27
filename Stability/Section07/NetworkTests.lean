import Stability.Section07.NetworkData

/-! Select the two tests only after the graph and the protected
reference executions have been fixed. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Probe
open Sensor Transport

variable {K : ℝ}
namespace Site
variable (Z : Site K)

set_option maxHeartbeats 800000 in
theorem realization (hd : Z.Decode) (hl : Z.Lifts) : Nonempty (Realization K) := by
  obtain ⟨S,Ψ,hs,hA,hB,hn,ho,h₁,h₂⟩ := Z.R.polynomial_tests Z.D Z.Y
  have disk (a : ℝ) (ha : 0 < a) : Z.L.Disk Z.D Z.Y Ψ a :=
    ⟨Z.meets a ha,Z.upward a ha,fun u hu s _ => ho a u (Z.away a ha u hu) s⟩
  let I := Z.L.inspect Z.D Z.Y S Ψ Z.r
  refine ⟨⟨Z.B,Z.L,Z.D,Z.Y,S,Ψ,Z.r,Z.pos,Z.width,hs,disk,fun e => ?_,?_⟩⟩
  · have ha : 0 < Z.param e := Inspection.positive _ _
    let L : I.Sections (Z.B.frame e) (Z.param e) :=
      ⟨Z.R.A,Z.R.B,fun u hu hu' => h₁ _ ha u hu (Z.planeA e u hu) hu'.le,
        fun u hu => h₂ _ u hu (Z.planeB e u hu)⟩
    refine ⟨L,Z.R.slab,fun u hu s _ => ho _ u hu s,?_⟩
    intro v σ d φ hv hσ hD hφ h₀ hφ₀ hstart hp hclear htime hpath hturn hcross
    obtain ⟨j,n,hpass,hmiss⟩ := hd e v σ d φ hv hσ hD hφ h₀ hφ₀ hstart
      (fun t ht => hn _ _ (hp t ht).le) hclear htime hpath hturn hcross
    refine ⟨j,n,?_,hmiss⟩
    intro i x y hx hy
    obtain ⟨⟨t,ht,htA,htD⟩,hb⟩ := hpass i x y hx hy
    -- The word itself displays j + T(j,n). Only the first test identifies j.
    obtain ⟨lo,hi⟩ := L.index _ htA (hp t (hx.1.trans ht.1))
    have he : j i = e := Angle.static_test zero_lt_one (Z.B.frame e).large
      (Z.B.frame e).small (Z.B.frame e).near₁ (Z.B.frame e).near₂ htD lo hi
    refine ⟨⟨t,ht,htA,htD⟩,?_⟩
    rw [he] at hb ⊢
    exact hb
  obtain ⟨M,C,hm,hc,p,H⟩ := hl
  refine ⟨M,C,hm,hc,p,fun e n hen => ?_⟩
  obtain ⟨A⟩ := H e n hen
  refine ⟨⟨A.v,A.θ,A.path,A.angle,A.start,?_,A.bounded,fun t => hA _ (A.first t),
    fun t s ht hb => hB _ (A.second t s ht hb),A.duration⟩⟩
  intro j t ht
  have hq := A.success j t ht
  have ha : 0 < Z.param e := Inspection.positive _ _
  exact ⟨mul_pos Z.pos (Z.L.up _ _ hq (Z.upward _ ha _ hq)),(disk _ ha).outside _ hq⟩

end Site
end Probe
end Stability.Radial.Lift
