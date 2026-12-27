import Stability.Section06.PeriodSegmentReady
import Stability.Section07.ChartPlacement
import Stability.Section07.ChartEmbedded

/-! # The interpreter and countdown circuits in three chart coordinates -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
variable {K : ℝ} {n b : ℕ} {H : Type}

theorem circuit (p : Circuit n H) (f : Symbol n H ≃ Stack.Letter b)
    {watch : Set Bool} (a : Stations p watch) {T : ℕ → ℕ → ℕ}
    (R : Choices K (b+1) T) : Embedded p f R.C R.η watch := by
  have hw : Width b (Parameter.base ^ R.C.m) R.η :=
    ⟨by linarith [R.C.large],R.eta,by linarith [R.thin,R.C.small],by simpa using R.digits.le⟩
  obtain ⟨o,h⟩ := WireEmbedding.ready p f (m := R.C.m) hw (by linarith [R.thin,R.C.small])
  exact WireEmbedding.Setup.embedded a R.C o h

theorem interpreter (hK : 1 < K) : InterpreterDrawing K := by
  obtain ⟨s,hs⟩ := WindowCode.lemma_4_2
  obtain ⟨b,f,hf⟩ := hs.numbered
  obtain ⟨R⟩ := choices hK (b+1) _ hs.strict
  obtain ⟨a⟩ := interpreter_stations s
  exact ⟨s,b,f,hf,R,circuit _ f a R⟩

theorem countdown : CountdownDrawing := by
  obtain ⟨d,hd⟩ := Countdown.lemma_A_3
  obtain ⟨b,f,hf⟩ := hd.numbered
  obtain ⟨R⟩ := choices (by norm_num : (1:ℝ) < 2) (b+1) (fun _ n => n) fun _ => strictMono_id
  obtain ⟨a⟩ := countdown_stations d
  exact ⟨d,b,f,hf,R,circuit _ f a R⟩

theorem geometry (hK : 1 < K) : Geometry K := (interpreter hK).geometry

theorem homogeneous_geometry : Homogeneous.Geometry := countdown.geometry

end Stability.Radial.Lift.Chart
