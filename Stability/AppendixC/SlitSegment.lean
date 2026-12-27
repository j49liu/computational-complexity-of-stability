import Stability.AppendixC.SlitSpace

/-! The energy equation holds on any solution segment. Its proof
uses only the three derivatives at the point being tested. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space

variable {C t : ℝ} {F : ℂ → ℂ} {γ : ℝ → E} {x : E}

theorem derivative (h : HasDerivAt γ (aux C F (γ t)) t) (hx : γ t ≠ 0) :
    HasDerivAt (fun u => energy (γ u)) (2 * (const (γ t)).P C 0 * energy (γ t)) t := by
  let X := unpack γ
  have hz : HasDerivAt X.z (X.v C t / 2 * X.z t) t := h.fst
  have hy : HasDerivAt X.Y (X.μ C F t • X.Y t + X.A t • X.M C F t) t := h.snd.fst
  have ht : HasDerivAt X.T (X.μ C F t * X.T t) t := h.snd.snd
  have hl : HasDerivAt X.L (2 * X.P C t * X.ω t * X.L t) t := by
    convert hz.norm_sq using 1
    · rfl
    rw [Complex.inner,mul_assoc _ (X.z t),Complex.mul_conj,Complex.normSq_eq_norm_sq,Path.v,Path.g]
    simp only [Path.L]
    simp [Complex.mul_re, sq]
    ring
  have ha : HasDerivAt X.A (2 * X.P C t * (1+X.ω t) * X.A t) t := by
    convert hy.norm_sq.add (ht.pow 2) using 1
    · rfl
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    norm_num [Path.A,Path.μ]
    ring
  change HasDerivAt X.s (2 * X.P C t * X.s t) t
  convert hl.add ha using 1
  · rfl
  have he : X.ω t * (X.L t + X.A t) = X.L t :=
    div_mul_cancel₀ _ (show 0 < X.s t from pos.mpr hx).ne'
  change 2 * X.P C t * (X.L t + X.A t) = _
  linear_combination -(2 * X.P C t) * he

theorem rate_bounds (hx : x ≠ 0) (hc : 0 < C) :
    -1-energy x ^2 ≤ (const x).P C 0 ∧ (const x).P C 0 ≤ -energy x^2+C*energy x := by
  let X := const x
  have hs : 0 < X.s 0 := pos.mpr hx
  have hd : 0 < X.D 0 := Dpos hx
  have hl := mul_nonneg hs.le (X.L_nonneg 0)
  have hq : 0 ≤ X.q 0 := div_nonneg hl hd.le
  have hq' : X.q 0 ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_left (X.A_nonneg _))
  have hu : 0 ≤ X.u 0 := div_nonneg (sq_nonneg _) hd.le
  have hu' : X.u 0 ≤ 1 := (div_le_one hd).mpr
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right hl))
  have hn := mul_nonneg hc.le (pow_nonneg hq 4)
  have hh := mul_le_of_le_one_right hn hu'
  have hm := mul_le_of_le_one_right hc.le (pow_le_one₀ hq hq' (n := 4))
  change -1-X.s 0 ^2 ≤ X.P C 0 ∧ X.P C 0 ≤ -X.s 0^2+C*X.s 0
  unfold Path.P
  constructor
  · linarith [pow_le_one₀ hq hq' (n := 8),mul_nonneg (mul_nonneg hn hu) hs.le]
  linarith [pow_nonneg hq 8,mul_le_mul_of_nonneg_right (hh.trans hm) hs.le]

end Space
end Stability.Slit
