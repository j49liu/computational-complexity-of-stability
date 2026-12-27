import Stability.Section09.CapLift
import Stability.Section09.CapExtract
import Stability.Section09.ExtendedWitness

/-! # Complete high-reward trajectories for all missing labels -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS Rates.Universal

theorem speed_clock [Fintype ι] {x : ℝ → Vec ι} (hx : Continuous x)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (m : ℕ) :
    PositiveIntegralClock (fun t => (speed a m (up (x t)))⁻¹) := by
  have hp (t : ℝ) := speed_pos ha m (show up (x t) none ≠ 0 from (height_pos _).ne')
  have hc : Continuous (fun t => height (x t)) := by
    exact (continuous_const.add (size_continuous.comp hx)).sqrt.inv₀
      (fun t => (Real.sqrt_pos.mpr (radius_pos _)).ne')
  exact positiveIntegralClock_of_uniformLowerBound
    ((continuous_const.mul ((hc.pow 2).pow m)).inv₀ fun t => (hp t).ne') one_pos
    fun t => (one_le_inv₀ (hp t)).mpr (speed_le ha' m (up_size _))

namespace Tests.Data
variable {N H : ℕ} (D : Data N H)

structure HighPath (D : Data N H) (e m : ℕ) (a b k c : ℝ)
    (Y : ℝ → Cap (Extra N)) (V : ℝ → Cap (Out H)) : Prop where
  base : ∀ t, size (Y t) = 1
  acc : ∀ t, size (V t) = 1
  left : ∀ t, HasDerivAt Y (baseRate (Y t)
    (speed a m (Y t) • D.dynamics e a⁻¹ (affine (Y t)))) t
  right : ∀ t, HasDerivAt V (accRate (V t)
    ((k * speed a m (Y t)) • D.output b (affine (Y t)))) t
  high : ∀ t, 4 ≤ payoff c (Y t) (V t)

theorem high_orbit {M : ℚ} {K : ℕ → ℕ} {L : ℕ} (hM : 1 ≤ M)
    (hw : D.Witnesses M K L) {e j : ℕ} (hj : ¬U e j) (m : ℕ) :
    let a := ((j:ℝ)+1)⁻¹
    let b := (1/2:ℝ)^(j+1)
    ∃ Y V, D.HighPath e m a b (gain M K L e b) (factor M) Y V := by
  intro a b
  let k := gain M K L e b
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  obtain ⟨x,A,hx⟩ := D.enlarged hw hj
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).1.continuousAt
  let C := speed_clock hc ha ha' m
  let τ := C.orderIso.symm
  let z := k • A
  have hτ (t : ℝ) : HasDerivAt (fun s => τ s) (speed a m (up (x (τ t)))) t := by
    apply (C.symm_hasDerivAt t).congr_deriv
    exact inv_inv _
  refine ⟨up ∘ x ∘ τ,down ∘ z ∘ τ,fun t => up_size _,fun t => down_size _,?_,?_,?_⟩
  · intro t
    have hd := (hx (τ t)).1.scomp t (hτ t)
    simp only [Function.comp_apply,affine_up,a,inv_inv]
    exact up_deriv hd
  · intro t
    have hd := ((hx (τ t)).2.2.1.const_smul k).scomp t (hτ t)
    simp only [Function.comp_apply,affine_up]
    rw [smul_smul,mul_comm] at hd
    exact down_deriv hd
  · intro t
    refine lift_high (x := x (τ t)) (z := z (τ t))
      (by exact_mod_cast factor_pos hM) (by exact_mod_cast factor_le hM) ?_
      (scaled hM (hx (τ t)).2.2.2)
    unfold factor
    push_cast
    exact (inv_le_inv₀ (by linarith [radius_pos (x (τ t)),(hx (τ t)).2.1]) (radius_pos _)).mpr
      (by linarith [(hx (τ t)).2.1])


end Tests.Data
end Stability.Reward

