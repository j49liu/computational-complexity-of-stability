import Stability.Section11.PowerRate

/-! Insert a second scale between a flat error and the original scale.
The exponent is chosen separately at each index. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology

variable {E : Type} [NormedAddCommGroup E] {r s : Rate} {x : ℕ → E}

theorem Rate.powers {j : ℕ → ℕ} (r : Rate)
    (h : ∀ k, ∀ᶠ i in along, k ≤ j i) :
    Flat r (fun i => r.val i ^ j i) := by
  intro k
  filter_upwards [h (k+1),r.pos,r.lt_one] with i hi hp hu
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos hp _)]
  refine (pow_le_pow_of_le_one hp.le hu.le hi).trans_lt ?_
  rw [pow_succ']
  exact mul_lt_of_lt_one_left (pow_pos hp _) hu

theorem Flat.intermediate (hx : Flat r x) :
    ∃ s : Rate, Flat r s.val ∧ Flat s x := by
  let test := fun i n : ℕ => ‖x i‖ < r.val i ^ (n*n)
  let j := fun i => Nat.findGreatest (test i) i
  have hlarge (k : ℕ) : ∀ᶠ i in along, k ≤ j i := by
    filter_upwards [late k,hx (k*k)] with i hi h
    exact Nat.le_findGreatest hi (show test i k from h)
  have hp : ∀ᶠ i in along, 0 < r.val i ^ j i :=
    r.pos.mono (fun _ h => pow_pos h _)
  have hf := r.powers hlarge
  let s : Rate := ⟨fun i => r.val i ^ j i,hp,hf.small⟩
  refine ⟨s,hf,fun k => ?_⟩
  filter_upwards [hlarge k,r.pos,r.lt_one,hx 0] with i hi hv hu h
  have he : test i (j i) := Nat.findGreatest_spec (Nat.zero_le i) (show test i 0 from h)
  change ‖x i‖ < (r.val i ^ j i)^k
  rw [← pow_mul]
  exact he.trans_le (pow_le_pow_of_le_one hv.le hu.le (Nat.mul_le_mul_left _ hi))

theorem Flat.enlarge (h : Flat r x) :
    ∃ s : Rate, Flat r s.val ∧ ∀ᶠ i in along, ‖x i‖ < s.val i := by
  obtain ⟨s,hs,hx⟩ := h.intermediate
  exact ⟨s,hs,by simpa using hx 1⟩

theorem Flat.div_scale {u : ℕ → ℝ} (h : Flat r (fun i => r.val i * u i)) : Flat r u := by
  intro k
  filter_upwards [r.pos,h (k+1)] with i hi hh
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos hi,pow_succ'] at hh
  exact lt_of_mul_lt_mul_left hh hi.le

theorem Flat.times {u v : ℕ → ℝ} {a : ℝ} (hu : Flat r u) (hv : Tendsto v along (𝓝 a)) :
    Flat r (fun i => u i * v i) := by
  apply hu.bound (C := ‖a‖+1) (by positivity)
  filter_upwards [hv.norm.eventually_lt_const (show ‖a‖ < ‖a‖+1 by linarith)] with i hi
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)

theorem Flat.of_add {u v : ℕ → ℝ} (h : Flat r (fun i => u i + v i)) (g : Flat r v) :
    Flat r u := by
  simpa using h.sub g

/-- A flat entry is required to vanish exactly. -/
def Clean (r : Rate) (a : ℕ → ℝ) := Flat r a → ∀ᶠ i in along, a i = 0

end Stability.PowerBound
