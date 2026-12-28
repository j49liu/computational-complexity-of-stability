import Stability.AppendixD.Arithmetic.Model

/-! Two consecutive powers test whether the rescaled fractional part
of the first power is near an integer. The identity for the remainder
exhibits an exact double zero at the base integer. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Filter Scale

def remainder (p : ℕ) (x y : ℝ) :=
  ((p:ℝ)+1) * x^(p+2) - ((p:ℝ)+2) * y * x^(p+1) + y^(p+2)

theorem remainder_step (p : ℕ) (x y : ℝ) :
    remainder (p+1) x y =
      y * remainder p x y + ((p:ℝ)+2) * x^(p+1) * (x-y)^2 := by
  unfold remainder
  push_cast
  ring

variable {s : Scale} {x y : ℕ → ℝ} {a b : ℤ}

theorem remainder_bound (p : ℕ) (hx : s.Growth x a) (hy : s.Growth y a)
    (hd : s.Growth (fun n => x n - y n) b) :
    s.Growth (fun n => remainder p (x n) (y n)) (a * p + 2*b) := by
  induction p with
  | zero =>
    apply ((hd.pow 2).enlarge (by simp; omega : b*↑(2:ℕ) ≤ a*↑(0:ℕ)+2*b)).congr
    intro n
    unfold remainder
    simp
    ring
  | succ p ih =>
    have h₁ := (hy.mul ih).enlarge
      (show a+(a*p+2*b) ≤ a*↑(p+1:ℕ)+2*b by push_cast; exact le_of_eq (by ring))
    have h₂ := (((hx.pow (p+1)).scale ((p:ℝ)+2)).mul (hd.pow 2)).enlarge
      (show a*↑(p+1:ℕ)+b*↑(2:ℕ) ≤ a*↑(p+1:ℕ)+2*b by push_cast; omega)
    exact (h₁.add h₂).congr fun _ => (remainder_step _ _ _).symm

variable {ι : Type} [Fintype ι] {N : ℕ} {T : ℕ → ℝ} {w : ℕ → ℤ}

def originOrder (ι : Type) [Fintype ι] (N : ℕ) : ℤ :=
  -↑(3*N*(base ι+1))

structure NearInteger (s : Scale) (ι : Type) [Fintype ι] (N : ℕ)
    (T : ℕ → ℝ) (w : ℕ → ℤ) : Prop where
  time : s.Growth T 1
  delta : s.Growth (fun n => fast N (T n) - (w n:ℝ)) (originOrder ι N)

theorem NearInteger.size (h : NearInteger s ι N T w) :
    s.Growth (fun n => (w n:ℝ)) (↑(3*N:ℕ)) := by
  have ht : s.Growth (fun n => fast N (T n)) ↑(3*N:ℕ) :=
    (h.time.pow (3*N)).enlarge (by simp)
  have hd := h.delta.enlarge (show originOrder ι N ≤ ↑(3*N:ℕ) by unfold originOrder; omega)
  exact (ht.sub hd).congr fun n => sub_sub_cancel _ _

theorem NearInteger.remainder (h : NearInteger s ι N T w) (i : ι) :
    s.Growth (fun n => Arithmetic.remainder (exponent (some i)) (fast N (T n)) (w n))
      (-6*(N:ℤ)) := by
  have ht : s.Growth (fun n => fast N (T n)) ↑(3*N:ℕ) :=
    (h.time.pow (3*N)).enlarge (by simp)
  apply (remainder_bound _ ht h.size h.delta).enlarge
  have ha := Nat.mul_le_mul_left (3*N) (exponent_le (some i))
  unfold originOrder
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at ha
  rw [← Nat.cast_mul, Nat.mul_add _ _ 1, Nat.mul_one]
  omega

def phaseError (i : ι) (w l k : ℤ) (N : ℕ) (t : ℝ) :=
  ((exponent (some i):ℝ)+2) * w * (low i N t - l) - k

def translation (i : ι) (w l : ℤ) :=
  ((exponent (some i):ℤ)+2)*w*l - w^(exponent (some i)+2)

theorem phase_identity (i : ι) (w l k : ℤ) (N : ℕ) (t : ℝ) :
    high i N t - ((translation i w l + k : ℤ):ℝ) =
      remainder (exponent (some i)) (fast N t) w + phaseError i w l k N t := by
  unfold translation high remainder phaseError low
  push_cast
  ring

theorem sin_period (x : ℝ) (l : ℤ) :
    sin (2 * π * x) = sin (2 * π * (x-l)) := by
  rw [mul_sub,mul_comm (2*π) (l:ℝ),sin_sub_int_mul_two_pi]

theorem gap_period (x : ℝ) (l : ℤ) :
    gap x = gap (x-l) := by
  unfold gap
  rw [mul_sub,mul_comm (2*π) (l:ℝ),cos_sub_int_mul_two_pi]

theorem NearInteger.readout_estimate (h : NearInteger s ι N T w)
    (i : ι) (l k : ℕ → ℤ)
    (hz : s.Growth (fun n => low i N (T n) - l n) (-2*(N:ℤ)))
    (he : s.Growth (fun n => phaseError i (w n) (l n) (k n) N (T n)) (-↑N)) :
    s.Growth (fun n => readout N (T n) i - 2*π*k n) (-↑N) := by
  let p : ℝ := (exponent (some i):ℝ) + 2
  have ht : s.Growth (fun n => fast N (T n)) ↑(3*N:ℕ) :=
    (h.time.pow (3*N)).enlarge (by simp)
  have h₁ := ((ht.scale p).mul hz.sinError).enlarge
    (show ↑(3*N:ℕ) + 3*(-2*(N:ℤ)) ≤ -↑N by omega)
  have h₂ := ((h.delta.mul hz).scale (2*π*p)).enlarge
    (show originOrder ι N + -2*(N:ℤ) ≤ -↑N by unfold originOrder; omega)
  apply ((h₁.add h₂).add (he.scale (2*π))).congr
  intro n
  unfold readout phaseError p
  rw [sin_period (low i N (T n)) (l n)]
  ring

end Stability.Isolation.Arithmetic
