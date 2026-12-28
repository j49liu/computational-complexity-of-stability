import Stability.AppendixD.Compiler.Bounds
import Stability.AppendixD.GeneralScale

/-! # Controlling the inward term and the optional phase correction

On X ≤ A with A ≥ 1, the correction multiplies the inward term
by at most A^3. The spare power of σ absorbs this constant.
-/
noncomputable section
namespace Stability.Isolation.Compiler.Rows
open Offsets Stability.Isolation.Geometry ClockTime.GeneralScale Filter Topology
variable {f g : Test} {p : Plan f g} {z : p.Choice} (r : Rows z)

theorem coordinate_bound {x : State} {A : ℝ} (hA : 1 ≤ A) (hx : X x ≤ A) :
    |x.1 0| ≤ A := by
  have h : x.1 0 ^ 2 ≤ X x := by
    rw [X,Z]
    linarith [sq_nonneg (x.1 1),W_nonneg x]
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (zero_le_one.trans hA)

theorem times_noise (p : Plan f g) (σ : ℝ) :
    σ^target p = σ^(p.L+2) * noise (M p.L) σ * σ := by
  unfold target noise damping
  rw [← pow_add,← pow_add,← pow_succ]
  congr 1
  omega

theorem small_terms (e : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ x, s (z.limit e) x = σ → X x ≤ A →
      let v := σ^q p / r.D e x
      0 ≤ v ∧ v ≤ σ^(p.L+2) * noise (M p.L) σ ∧
      |X x^2 * v * x.1 0| ≤ noise (M p.L) σ := by
  have hA' : 0 < A := by linarith
  have hc : 0 < z.limit e := z.positive e
  filter_upwards [r.loss e,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < (A^3)⁻¹))]
    with σ hh hσ hσc hσA
  change 0 < σ at hσ
  change σ < z.limit e at hσc
  change σ < (A^3)⁻¹ at hσA
  have h₁ := hσc.trans (z.lt_one e)
  have h₂ : A^3 * σ ≤ 1 := by
    rw [inv_eq_one_div] at hσA
    exact ((lt_div_iff₀' (by positivity)).mp hσA).le
  intro x hs hx
  let v := σ^q p / r.D e x
  have ha := off_axes (hs.trans_lt hσc)
  have hd := r.interior e x ha.1 ha.2 (hσ.trans_eq hs.symm)
  have hv : 0 ≤ v := by unfold v; positivity
  have hm : v ≤ σ^target p := hh x hs
  rw [times_noise p] at hm
  have hn : 0 ≤ noise (M p.L) σ := by unfold noise damping; positivity
  refine ⟨hv,hm.trans (mul_le_of_le_one_right (by positivity) h₁.le),?_⟩
  change |X x ^ 2 * v * x.1 0| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ X x^2*v)]
  calc
    X x^2 * v * |x.1 0| ≤ A^2 * (σ^(p.L+2) * noise (M p.L) σ * σ) * A :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (X_nonneg x) hx 2) hm hv (by positivity))
        (coordinate_bound hA hx) (abs_nonneg _) (by positivity)
    _ = (A^3 * σ) * (σ^(p.L+2) * noise (M p.L) σ) := by ring
    _ ≤ noise (M p.L) σ := (mul_le_of_le_one_left (by positivity) h₂).trans
        (mul_le_of_le_one_left hn (pow_le_one₀ hσ.le h₁.le))

end Stability.Isolation.Compiler.Rows
