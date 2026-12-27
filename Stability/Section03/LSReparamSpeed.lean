import Stability.Section03.LSReparamAngle

/-! Clock speed as a polynomial observable and its expression in the
normalized doubled-angle chart. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate

variable {S : Set ℝ} {D : Formula} {F : Four} {ℓ e H N : ℕ} {t : Time}
  {p : ℝ → Point} {w : List Letter}

theorem observable_continuous (P : Formula) (he : ∀ s ∈ S, p s input = (e:ℝ))
    (hc : ContinuousOn (fun s => raw (p s)) S) :
    ContinuousOn (fun s => value (p s) P) S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp; exact continuousOn_const
  | add P Q ih jh => simp only [map_add]; exact ih.add jh
  | mul_X P i ih =>
    simp only [map_mul,value_coord]
    apply ih.mul
    cases i
    · exact continuousOn_const.congr he
    · exact hc.fst.fst
    · exact hc.fst.snd
    · exact hc.snd.fst
    · exact hc.snd.snd

theorem read_continuous (F : Four) (he : ∀ s ∈ S, p s input = (e:ℝ))
    (hc : ContinuousOn (fun s => raw (p s)) S) :
    ContinuousOn (fun s => F.read (p s)) S :=
  ((observable_continuous F.a he hc).prodMk (observable_continuous F.b he hc)).prodMk
    ((observable_continuous F.u he hc).prodMk (observable_continuous F.v he hc))

theorem clock_rate (hi : Implements D F w ℓ H N) (y : Chart) :
    rotRate (raw y.pt).1 (F.read y.pt).1 = value y.pt D * chi ℓ y.pt := by
  have hp : 0 < y.pt z₁^2 + y.pt z₂^2 := Fraction.Zpos y
  rw [(hi y).2]
  simp only [rotRate,velocity,raw,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  ring

end Stability.Pulses.Word
