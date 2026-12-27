import Stability.Section09.Polar

/-! # Constructing the physical solution from a radius and an angular trajectory -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

open Plane
namespace Rotor.Shell
variable {A : Rotor N H} {e m : ℕ} {F : Point N H → Point N H} {C : ℝ}
    {v : ℝ → Point N H} {s : ℝ → ℝ} (h : A.Shell e m F)
include h

theorem deriv (hv : A.Path e v) (hs : A.Radial v C s) {τ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ τ t) (hτ : HasDerivAt τ (s (τ t)^m) t) :
    HasDerivAt (fun u => inflate (s (τ u)) (v (τ u))) (F (inflate (s (τ t)) (v (τ t)))) t := by
  have hp := hs.1.pos ht
  apply (((hs.root ht).smul (hv.deriv (τ t))).scomp t hτ).congr_deriv
  rw [inflate,h.eval _ (Real.sqrt_pos.mpr hp) _ (hv.unit _),A.radial_eq (hv.aligned _),
    pow_succ,pow_mul,Real.sq_sqrt hp.le]
  module

theorem trajectory (hv : A.Path e v) (hs : A.Radial v C s) :
    ∃ γ, ODE.Solves F (inflate (s 0) (v 0)) γ ∧ Linked V m γ s ∧
      ∀ t, 0 < t → ∃ u, 0 < u ∧ γ t = inflate (s u) (v u) := by
  obtain ⟨τ,h₀,hm,hd,hi⟩ := hs.1.inverse_clock m
  let γ := fun t => inflate (s (τ t)) (v (τ t))
  exact ⟨γ,⟨by simp [γ,h₀],fun t ht =>
    (h.deriv hv hs (h₀.symm.le.trans (hm.monotone ht)) (hd t ht)).hasDerivWithinAt⟩,
    fun t ht => by simp only [γ,hi t ht]; exact value (hs.1.pos ht) (hv.unit t),
    fun t ht => ⟨τ t,h₀.symm.trans_lt (hm ht),rfl⟩⟩

theorem realize (hc : A.Bound C) (hv : A.Path e v) {a : ℝ} (ha : 0 < a) :
    ∃ s γ, s 0 = a ∧ A.Radial v C s ∧ ODE.Solves F (inflate a (v 0)) γ ∧ Linked V m γ s ∧
      ∀ t, 0 < t → ∃ u, 0 < u ∧ γ t = inflate (s u) (v u) := by
  obtain ⟨s,hs,hr⟩ := radius hc hv ha
  obtain ⟨γ,hγ,hl,ht⟩ := h.trajectory hv hr
  rw [hs] at hγ
  exact ⟨s,γ,hs,hr,hγ,hl,ht⟩

theorem trivial : ODE.Solves F 0 (fun _ => 0) :=
  ⟨rfl,fun t _ => ((hasDerivAt_const t (0 : Point N H)).congr_deriv h.zero.symm).hasDerivWithinAt⟩

theorem stationary (γ : ℝ → Point N H) (hγ : ODE.Solves F 0 γ) :
    ∀ t, 0 ≤ t → γ t = 0 :=
  fun _ ht => hγ.unique h.trivial h.lip (mem_Ici.mpr ht)

end Rotor.Shell

end Angular
end Stability.Reward
