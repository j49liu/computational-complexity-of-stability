import Stability.AppendixD.Offsets.Collar
import Stability.AppendixD.Offsets.RationalGrid
import Stability.AppendixD.Clock.Turn
import Stability.AppendixD.Clock.Density

/-! Combining the error from the regularized jumps with the cubic
error in the harmonic sums. The bound is primitive recursive in the
input index for any fixed integer bound for the weight. -/
noncomputable section
namespace Stability.Isolation.Offsets.Plan
open Real Clock Clock.Grid Set

variable {f g : Test} (p : Plan f g) {s k : ℝ} {e : ℕ}

def clock (hs : 0 < s) (hc : s ≤ p.cutoff e) : Schedule (Endpoint p.m) :=
  schedule (p.A e s) (p.D e s) cut coeffAt (phaseConst p.m) interior
    (p.opposite hs hc coeffAt_pole coeffAt_zero)

theorem phase_eq (hs : 0 < s) (hc : s ≤ p.cutoff e) :
    (p.clock hs hc).phase = basePhase p.m := rfl

theorem grid_collar (hs : 0 < s) (hc : s ≤ p.cutoff e) :
    (p.clock hs hc).Collar (s^p.halfOrder) :=
  p.collar_atan cut coeffAt _ interior _ hs hc node node_ge_one fun _ => rfl

def H (f g : Test) (k : ℝ) : Test := if k = 1 then f else g

theorem harmonic (hs : 0 < s) (hc : s ≤ p.cutoff e) (hk : k = 1 ∨ k = 2) :
    s^p.L * |H f g k e s| ≤ p.c e ∧
    ‖harmonics k (List.ofFn (p.A e s)) - (↑(8*π*s^M p.L):ℂ) * H f g k e s‖ ≤
      p.c e*s^(M p.L+4) := by
  have hs' := hc.trans (p.cutoff_lt _).le
  rcases hk with rfl|rfl
  · rw [H,ite_eq_left rfl]
    exact p.harmonic₁ e hs hs'
  rw [H,ite_eq_right (by norm_num : (2:ℝ) ≠ 1)]
  exact p.harmonic₂ e hs hs'

def residueBound (m : ℕ) : ℕ := ⌈∑ i : Endpoint m, |coeffQ i|^3⌉₊

theorem residue_le (m : ℕ) :
    ∑ i : Endpoint m, |coeffAt i|^3 ≤ (residueBound m:ℝ) := by
  have h : (∑ i : Endpoint m, |coeffQ i|^3 : ℚ) ≤ residueBound m := Nat.le_ceil _
  have h' := Rat.cast_le (K := ℝ) |>.mpr h
  simpa using h'

def jumpBound (m B : ℕ) : ℕ :=
  (2*4*2*(64*residueBound m)+4*Fintype.card (Endpoint m))*B

def momentBound (B e : ℕ) : ℕ := jumpBound p.m B + p.c e

theorem momentBound_prim (B : ℕ) : Primrec (p.momentBound B) :=
  Primrec.nat_add.comp (.const _) p.c_prim

theorem clock_error (hs : 0 < s) (hc : s ≤ p.cutoff e) :
    (p.clock hs hc).error ≤ 64 * residueBound p.m := by
  have hp : π^3/3 ≤ 64 := by
    have h := pow_le_pow_left₀ pi_pos.le pi_le_four 3
    linarith
  exact mul_le_mul hp (residue_le p.m) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

theorem regularized_error (hs : 0 < s) (hc : s ≤ p.cutoff e) (hk : k = 1 ∨ k = 2)
    {W : ℝ → ℝ} {B : ℕ} (hw : Continuous W) (hb : ∀ t ∈ Icc 0 (2*π), |W t| ≤ B) :
    ‖moment W (p.clock hs hc).primitive k - moment W (p.clock hs hc).ideal k‖ ≤
      jumpBound p.m B * s^(M p.L+4) := by
  have ht : |k| ≤ 2 := by rcases hk with rfl|rfl <;> norm_num
  have hj := p.clock_error hs hc
  have hn := (p.clock hs hc).error_nonneg
  apply le_trans ((p.clock hs hc).integral_error k (p.grid_collar hs hc)
    (hw.intervalIntegrable _ _) hb)
  have hu : s^p.halfOrder ≤ s^(M p.L+4) :=
    pow_le_pow_of_le_one hs.le (hc.trans (p.cutoff_lt _).le) (by have := p.half_large; omega)
  unfold jumpBound
  push_cast
  gcongr
  nlinarith [pi_le_four,abs_nonneg k]

variable {W : ℝ → ℝ}

theorem ideal_moment (hs : 0 < s) (hc : s ≤ p.cutoff e) (hk : k = 1 ∨ k = 2)
    (hw : Continuous W)
    (ha : ∀ i : Fin p.m, positiveArc cut (sample W (basePhase p.m) k) i = coeff (10^6) k)
    (hd : ∀ i : Fin p.m, negativeArc cut (sample W (basePhase p.m) k) i = coeffNeg (10^6) k) :
    moment W (p.clock hs hc).ideal k =
      coeff (10^6) k * harmonics k (List.ofFn (p.A e s)) := by
  unfold clock
  rw [common_arc_moment (A := p.A e s) (D := p.D e s) (b := coeffAt)
    (g := phaseConst p.m) (ht := interior) (hop := p.opposite hs hc coeffAt_pole coeffAt_zero)
    Grid.order hw ha hd,p.negative e _ k hk,mul_zero,add_zero]

/-- Quantitative form of the prescribed moment identity for both
harmonics on the same schedule. -/
theorem moment_bound (hs : 0 < s) (hc : s ≤ p.cutoff e) (hk : k = 1 ∨ k = 2)
    {B : ℕ} (hw : Continuous W) (hb : ∀ t ∈ Icc 0 (2*π), |W t| ≤ B)
    (ha : ∀ i : Fin p.m, positiveArc cut (sample W (basePhase p.m) k) i = coeff (10^6) k)
    (hd : ∀ i : Fin p.m, negativeArc cut (sample W (basePhase p.m) k) i = coeffNeg (10^6) k) :
    ‖moment W (p.clock hs hc).primitive k -
      (↑(8*π*s^M p.L):ℂ) * H f g k e s * coeff (10^6) k‖ ≤
      p.momentBound B e * s^(M p.L+4) := by
  rw [momentBound,Nat.cast_add,add_mul]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (moment W (p.clock hs hc).ideal k) _)
  apply add_le_add (p.regularized_error hs hc hk hw hb)
  rw [p.ideal_moment hs hc hk hw ha hd,mul_comm _ (coeff _ k),← mul_sub,norm_mul]
  have hcoeff : ‖coeff (10^6) k‖ ≤ 1 :=
    (coeff_bound (by norm_num : (0:ℝ) < 10^6) k).trans (by linarith [pi_le_four])
  exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans (p.harmonic hs hc hk).2

end Stability.Isolation.Offsets.Plan
