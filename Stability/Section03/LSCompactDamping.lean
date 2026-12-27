import Stability.Section03.LSCompactCoefficients
import Stability.Section03.LSInvariantFlow
import Stability.Section03.LSBounded

/-! Cubic damping for the actual polynomial solution. -/
noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ}
    (A : Coded P a D J d)

variable {w : List Letter} {e H N : ℕ} {x : Space 2} {s : ℝ}

theorem X_deriv (hi : Implements A.Q (A.F (A.exponent e)) w (A.exponent e) H N)
    (hl : (A.flow e).live x s) (r : Chart)
    (hr : r.pt = Coding.atPoint e ((A.flow e).run x s)) :
    HasDerivAt (X ∘ (A.flow e).run x)
      (value r.pt A.Q * (chi (A.exponent e) r.pt * (angular w H N r).1 -
        ((r.t:ℝ)^(N+4))⁻¹ * (1+r.x.1)^3)) s := by
  have hd := A.raw_flow hl
  rw [← hr,(hi r).2] at hd
  have hw := (ContinuousLinearMap.snd ℝ State State).hasFDerivAt.comp_hasDerivAt s hd
  have hu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw
  have hv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw
  convert (hu.pow 2).add (hv.pow 2) using 1
  · funext u; rfl
  have hp := r.pos
  have hx := r.radius
  unfold wSq at hx
  simp [raw,← hr,velocity,radialPart,damping]
  generalize phasePart w H N r = b
  generalize (angular w H N r).1 = u
  generalize chi (A.exponent e) r.pt = χ
  generalize value r.pt A.Q = q
  generalize ((r.t:ℝ)^(N+4))⁻¹ = g
  field_simp
  rw [← hx]
  ring


/-- At a given time with X ≥ 1, the radial pulse divided by X²
is a bounded coefficient in the differential inequality. -/
theorem compact_damping (hi : Implements A.Q (A.F (A.exponent e)) w (A.exponent e) H N)
    (S W : ℝ) (_hS : 0 ≤ S) (hW : 1 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖u‖ ≤ S → (Z u)⁻¹ ∈ Ioc 0 W →
      ∀ s, 0 < s → (A.flow e).live u s → 1 ≤ X ((A.flow e).run u s) →
        Damped (N+4) (Z u)⁻¹ K (X ∘ (A.flow e).run u) s := by
  let R := 2*S^2
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨K,hK,h⟩ := angular_bound w H N e hR (by linarith : 0 ≤ W)
  let L := (1+√R)^(A.exponent e)
  have hp : 0 ≤ L := by unfold L; positivity
  refine ⟨L*K,mul_nonneg hp hK,?_⟩
  intro u hu hz s _ hl hx
  have h₀ : 0 < Z ((A.flow e).run u s) := by rw [A.conserve hl]; exact inv_pos.mp hz.1
  obtain ⟨r,hr,he⟩ := covers (Coding.atPoint e ((A.flow e).run u s)) e rfl h₀
    (zero_lt_one.trans_le hx)
  have ht : (r.t:ℝ)⁻¹ = Z u := by rw [← r.time,hr,zSq_atPoint,A.conserve hl]
  have hw : (r.t:ℝ) = (Z u)⁻¹ := by rw [← ht,inv_inv]
  have hh : (r.t:ℝ)⁻¹ ≤ R := ht.le.trans ((Z_le u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (by norm_num)))
  have ha : X ((A.flow e).run u s) = r.x.1 := by rw [← r.radius,hr,wSq_atPoint]
  let b := chi (A.exponent e) r.pt * (angular w H N r).1
  have hb : |b| ≤ L*K*r.x.1^2 := by
    unfold b
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (chi_bound r _ hh) (h _ he hh (hw.le.trans hz.2) (hx.trans ha.le))
      (abs_nonneg _) hp
  have hpos : 0 < r.x.1 := r.pos
  refine ⟨0,0,b/r.x.1^2,value r.pt A.Q,by rw [abs_zero]; positivity,
    by rw [abs_zero]; positivity,?_,(A.time r).le,?_⟩
  · rw [abs_div,abs_of_pos (by positivity : 0 < r.x.1^2),div_le_iff₀ (by positivity)]
    exact hb
  simpa only [Function.comp_apply,ha,← hw,zero_mul,add_zero,zero_add,
    div_mul_cancel₀ _ (by positivity : r.x.1^2 ≠ 0),b] using A.X_deriv hi hl r hr

end Stability.Pulses.Word.Coded
