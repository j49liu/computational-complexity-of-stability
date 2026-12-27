import Stability.Section07.ChartCircuit
import Stability.Section07.NetworkTests
import Stability.Section07.ChartChain

/-! # Lemma 7.2. An orbit for each missing integer

The chart fixes the printing clock before the polynomial degree is
chosen. For each sufficiently large degree, a single exponent works
for every program and every missing integer. The barrier applies to
all forward times, including an incomplete final passage. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Scalar Numeric Rates

variable {K : ℝ}

theorem ChartFamily.radius_orbit {d : ℕ} (D : ChartFamily 2 d K)
    (e n : ℕ) (hn : ¬ Universal.U e n) :
    ∃ x u, ODE.Solves (D.V e).field x u ∧
      radius x ^ 2 = Angle.scale 1 (Parameter.base ^ D.C.m) (e + D.C.T e n) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ radius (u t) := by
  have hf : LocallyLipschitz (D.V e).field := by
    rw [← D.identity,← Template.program_field]
    exact (Poly.name _ _).locallyLipschitz
  obtain ⟨x,u,hu,hx,δ,w,L,v,T,hδ,hw,hs,hv,hL,hcost,htr⟩ :=
    (D.instanceAt e).geometry.lift hf n hn
  refine ⟨x,u,hu,hx,Real.exp (Barrier.floorLevel ((D.C.frame e).S.q n) δ),
    Real.exp_pos _,fun t ht => ?_⟩
  exact ((htr t ht).lower ((D.C.frame e).S.pos n) hδ hw hs hv hL hcost).le

namespace Lift
open Counter.Print

namespace Probe.Site
open Sensor Transport

set_option maxHeartbeats 800000 in
/-- Keep the original constants, including the schedule, when choosing
the two polynomial tests. -/
theorem realization_at (Z : Site K) (hd : Z.Decode) (hl : Z.Lifts) :
    ∃ R : Realization K, R.B = Z.B := by
  obtain ⟨S,Ψ,hs,hA,hB,hn,ho,h₁,h₂⟩ := Z.R.polynomial_tests Z.D Z.Y
  have disk (a : ℝ) (ha : 0 < a) : Z.L.Disk Z.D Z.Y Ψ a :=
    ⟨Z.meets a ha,Z.upward a ha,fun u hu s _ => ho a u (Z.away a ha u hu) s⟩
  let I := Z.L.inspect Z.D Z.Y S Ψ Z.r
  refine ⟨⟨Z.B,Z.L,Z.D,Z.Y,S,Ψ,Z.r,Z.pos,Z.width,hs,disk,fun e => ?_,?_⟩,rfl⟩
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
    obtain ⟨lo,hi⟩ := L.index _ htA (hp t (hx.1.trans ht.1))
    have he : j i = e := Angle.static_test zero_lt_one (Z.B.frame e).large
      (Z.B.frame e).small (Z.B.frame e).near₁ (Z.B.frame e).near₂ htD lo hi
    rw [he] at hb
    exact ⟨⟨t,ht,htA,htD⟩,by rw [he]; exact hb⟩
  obtain ⟨M,C,hm,hc,p,H⟩ := hl
  refine ⟨M,C,hm,hc,p,fun e n hen => ?_⟩
  obtain ⟨A⟩ := H e n hen
  refine ⟨⟨A.v,A.θ,A.path,A.angle,A.start,?_,A.bounded,fun t => hA _ (A.first t),
    fun t s ht hb => hB _ (A.second t s ht hb),A.duration⟩⟩
  intro j t ht
  have hq := A.success j t ht
  have ha : 0 < Z.param e := Inspection.positive _ _
  exact ⟨mul_pos Z.pos (Z.L.up _ _ hq (Z.upward _ ha _ hq)),(disk _ ha).outside _ hq⟩

end Probe.Site

namespace Patch
open Columns
variable {J l : ℕ} (P : Patch J) {B : Constants K} {b : Budget}

set_option maxHeartbeats 900000 in
/-- Choose the degree adjustment before specializing the parameter. -/
theorem uniform_degrees (hJ : 0 < J) (h : P.Fits l) (hv : P.Sound B.m)
    (route : P.Routing B l b) (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ D : ChartFamily 2 d K, D.C = B ∧
      (∃ k, ∀ e, (D.V e).k = k) ∧ ∀ e, Gaussian.ZeroJet p (D.V e).field := by
  let C := P.lift h
  obtain ⟨γ,_,hd⟩ := C.damping
  let k₀ := b.threshold (Parameter.base ^ B.m) B.w (γ:ℝ) (exponent l p) J
    (by linarith [B.large]) B.turn hd.1
  refine ⟨order l p (max (4*J+1) k₀),fun d hd' => ?_⟩
  obtain ⟨k,hk,i,hi,hdeg⟩ := Columns.all_degrees _ _ _ w hd'
  obtain ⟨hk',hbudget⟩ := max_le_iff.mp hk
  have hs : 4*J < k := hk'
  obtain ⟨L,hL,hdegree⟩ := C.exact_table p k hd.1 hJ hs (P.leading h hv) i hi
  let V := P.sphere h hv hd p k hs.le i
  have he (e : ℕ) : Template.eval L (val (Parameter.code B.m e)) = (V e).field := by
    rw [hL]
    exact (P.physical _ _ _ _ _ _ _ _).symm
  have hf (e : ℕ) : LocallyLipschitz (V e).field := by
    rw [← he,← Template.program_field]
    exact (Poly.name _ _).locallyLipschitz
  refine ⟨⟨B,b,L,V,he,hdeg ▸ hdegree,fun _ => hbudget,
    fun e => P.readings route (hf e),fun e => P.selected route (hf e)⟩,
    rfl,⟨k,fun _ => rfl⟩,fun e => ?_⟩
  change Gaussian.ZeroJet p (V e).field
  rw [← he,hL]
  exact C.jet _ _ hd.1 hJ hs (P.leading h hv) i hi e

end Patch

/-- One schedule and one scale base suffice for all sufficiently large
degrees. Within each degree, the exponent is independent of both indices. -/
theorem lemma_7_2 (hK : 1 < K) (p : ℕ) :
    ∃ (C : Constants K) (c : Padding.Cost), Primrec₂ c ∧ C.T = Padding.clock c ∧
      ∃ d₀, ∀ d ≥ d₀, ∃ D : ChartFamily 2 d K, D.C = C ∧
        (∃ k, ∀ e, (D.V e).k = k) ∧ (∀ e, Gaussian.ZeroJet p (D.V e).field) ∧
        ∀ e n, ¬ Universal.U e n →
          ∃ x u, ODE.Solves (D.V e).field x u ∧
            radius x ^ 2 = Angle.scale 1 (Parameter.base ^ C.m) (e + Padding.clock c e n) ∧
            ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → a ≤ radius (u t) := by
  obtain ⟨P,F,r,hr,hw,⟨c,hc,ht⟩,hs,ha⟩ := (Chart.geometry hK).scheduled
  obtain ⟨R,hR⟩ := (P.site F r hr hw).realization_at
    (hs.forward hr hw).decode (ha.supplies.lifts hr hw)
  change R.B = F at hR
  obtain ⟨_,_,Q,_,hj,hl,hq,hu⟩ := Inspection.physical _ R.geometry
  obtain ⟨d₀,H⟩ := Q.uniform_degrees hj hl hq hu p
  refine ⟨F,c,hc,ht,d₀,fun d hd => ?_⟩
  obtain ⟨D,hD,hk,hjet⟩ := H d hd
  refine ⟨D,hD.trans hR,hk,hjet,fun e n hn => ?_⟩
  simpa only [hD,hR,ht] using D.radius_orbit e n hn

end Lift
end Stability.Radial
