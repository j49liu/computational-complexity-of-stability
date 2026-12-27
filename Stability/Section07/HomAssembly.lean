import Stability.Section07.HomReadout

/-! Assemble the homogeneous reduction from a smooth countdown
layout. The rational field, sensor, degree and clock come after
the local arrangement of the tubes and sections. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Radial Scalar Numeric Countdown.Midpoint
open Period.Routing (read read_smooth)
open Period.Routing.Chart (Success promote probe probe_q read_promote boost)
open Radial.Lift (Probe)
variable {K η : ℝ} {F : Constants K} {P : Lift.Chart} {d : Countdown.Devices}
  {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b} {seen : U → ℕ → Prop}

open Period.Routing (Close)
open Lift.Chart (FrameData sample gauge)

def Arranged (d : Countdown.Devices) (f : Panel.Symbol d.m d.H ≃ Stack.Letter b)
    (F : Constants K) (η : ℝ) :=
  ∃ (p : FrameData) (ε : ℝ) (n : ℕ) (t : Fin n → p.Tube),
    0 < ε ∧ (∀ x ∈ p.W, ContDiffAt ℝ 2 p.p x) ∧
    ∀ g : p.Field, g.Tracks p.p →
      Close p.W ε p.p g.F → Close p.W ε p.X (read g.X) → Close p.W ε p.Y (read g.Y) →
      (∀ j, (t j).Controlled g) →
      ∀ q : ℚ, ∃ W : p.Windows, Nonempty (Layout (W.chart g q) F (sample g W F η) d f η)

def Geometry :=
  ∃ (d : Countdown.Devices) (b : ℕ) (f : Panel.Symbol d.m d.H ≃ Stack.Letter b),
    Panel.Numbered f ∧ ∃ R : Choices 2 (b+1) (fun _ n => n), Arranged d f R.C R.η

theorem chart_width (R : Choices 2 (b+1) (fun _ n => n)) :
    Width b (Parameter.base ^ R.C.m) R.η :=
  ⟨by linarith [R.C.large],R.eta,by linarith [R.thin,R.C.small],
    by simpa using R.digits.le⟩

theorem geometry_of_arrangements
    (h : ∀ (d : Countdown.Devices), Countdown.Specification d →
      ∀ (b : ℕ) (f : Panel.Symbol d.m d.H ≃ Stack.Letter b), Panel.Numbered f →
      ∀ R : Choices 2 (b+1) (fun _ n => n), Width b (Parameter.base ^ R.C.m) R.η →
        Arranged d f R.C R.η) : Geometry := by
  obtain ⟨d,hd⟩ := Countdown.lemma_A_3
  obtain ⟨b,f,hf⟩ := hd.numbered
  obtain ⟨R⟩ := choices (by norm_num : (1:ℝ) < 2) (b+1) (fun _ n => n) fun _ => strictMono_id
  exact ⟨d,b,f,hf,R,h d hd b f hf R (chart_width R)⟩

theorem Geometry.homogeneous_ls (h : Geometry) :
    ∃ d₀, ∀ n ≥ 2, ∀ D ≥ d₀, AnnularReduction n D ∧
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n D i ∧ Homogeneous D (Poly.field n i))
        (fun i => Plane.ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n D i ∧ Homogeneous D (Poly.field n i) ∧
          NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
        (fun i => Plane.ODE.LS (Poly.field n i)) := by
  obtain ⟨d,b,f,hf,R,p,ε,n,t,he,hs,h⟩ := h
  obtain ⟨g,q,ht,hu,hx,hy,hc,hr⟩ := gauge t hs he R.thin
  obtain ⟨W,⟨v⟩⟩ := h g ht hu hx hy hc q
  obtain ⟨r,hr⟩ := hr W
  obtain ⟨_,_,⟨s⟩⟩ := Layout.section_data (chart_width R) hf r hr v
  exact s.homogeneous_ls

end Stability.Homogeneous

