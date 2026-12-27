import Stability.Section03.LSRat

/-! The actual list of operations gives rational functions on the
lifted chart. Each denominator is positive there. -/
noncomputable section
namespace Stability.Pulses.Word
open Real Stability.Pulses.Lie Coordinate

def angular (w : List Letter) (H N : ℕ) (r : Chart) :=
  driven w center H N ⟨r.e,r.t,r.x⟩ r.θ 0

namespace Fraction

theorem legal {f : Factor} (h : Legal f) : Fraction (fun r => f r.e r.t) := by
  induction h with
  | neg _ ih => exact ih.neg
  | mul _ _ ih jh => exact ih.mul jh
  | base h =>
    cases h with
    | rat a => exact rat a
    | param => exact parameter
    | pow n => exact clock.pow n
    | inv n => exact (clock.pow n).inv (fun r => pow_pos r.t.property n)

theorem weight (l : Letter) (H : ℕ) :
    Fraction (fun r => l.speed r.e r.t ((r.t:ℝ)^H)⁻¹) :=
  (legal l.legal).mul (((clock.pow H).inv (fun r => pow_pos r.t.property H)).pow l.n)

theorem kind (k : Kind) :
    Fraction (fun r => (k.field r.x).1) ∧ Fraction (fun r => (k.field r.x).2) := by
  cases k
  · exact ⟨one,zero⟩
  · exact ⟨radius,zero⟩
  · exact ⟨radius.pow 2,zero⟩
  · exact ⟨sφ,zero⟩
  · exact ⟨cφ,zero⟩
  · exact ⟨zero,one⟩
  · exact ⟨zero,radius⟩

theorem concentration (N : ℕ) : Fraction (fun r => rho r.t N) :=
  (clock.pow N).div (one.add (clock.pow N))
    (fun r => add_pos one_pos (pow_pos r.t.property _))

theorem pulse_kernel {n : ℕ} (i : Fin n) (N : ℕ) :
    Fraction (fun r => kernel r.t N (center i) r.θ) := by
  obtain ⟨a,b,ha,hb⟩ := rational_center i
  have hc : Fraction (fun r => cos (r.θ - center i)) :=
    ((cθ.mul (rat a)).add (sθ.mul (rat b))).congr
      (fun r => by rw [cos_sub,ha,hb])
  have h := concentration N
  apply (one.sub (h.pow 2)).div ((one.sub ((two.mul h).mul hc)).add (h.pow 2))
  intro r
  obtain ⟨hp,hu⟩ := rho_mem (N := N) r.t.property
  nlinarith [mul_le_of_le_one_right hp.le (cos_le_one (r.θ-center i)),
    sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)]

theorem actual_pulse (w : List Letter) (H N : ℕ) (i : Fin w.length) :
    Fraction (fun r => (pulse w center H N ⟨r.e,r.t,r.x⟩ r.θ i).1) ∧
      Fraction (fun r => (pulse w center H N ⟨r.e,r.t,r.x⟩ r.θ i).2) := by
  have h := pulse_kernel i N
  have hs := weight (w.get i) H
  have hk := kind (w.get i).k
  exact ⟨h.mul (hs.mul hk.1),h.mul (hs.mul hk.2)⟩

theorem angular_rat (w : List Letter) (H N : ℕ) :
    Fraction (fun r => (angular w H N r).1) ∧
      Fraction (fun r => (angular w H N r).2) := by
  simp only [angular,driven,Prod.fst_add,Prod.snd_add,zero_add,Prod.fst_sum,Prod.snd_sum]
  exact ⟨sum (fun i => (actual_pulse w H N i).1),sum (fun i => (actual_pulse w H N i).2)⟩

end Fraction
end Stability.Pulses.Word
