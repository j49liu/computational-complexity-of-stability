import Stability.Section07.Observe

/-! Recover the physical itinerary and the protected passage solely
from the chart motion, independently of the choice of parity. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology Set

namespace Patch
variable {J l : ℕ} (P : Patch J) {a : ℝ} {K : ℝ} {e : ℕ}
variable {B : Constants K} {b : Budget} {p k : ℕ} {γ : ℚ} {i : Option (Fin 4)}
  {h : P.Fits l} {hv : P.Sound B.m} {hd : (P.lift h).Damps γ} {hk : 4*J ≤ k}
  (route : P.Routing B l b) (hf : LocallyLipschitz (P.sphere h hv hd p k hk i e).field)


set_option maxHeartbeats 600000 in
include route hf in
theorem readings (x : E) (u : ℝ → E)
    (hu : ODE.Solves (P.sphere h hv hd p k hk i e).field x u)
    (hx : x ≠ 0) (hr : radius x ≤ 1) :
    ∃ z ∈ Icc 0 B.w, (B.frame e).Itinerary u
      ((P.sphere h hv hd p k hk i e).law.phase u z) := by
  let V := P.sphere h hv hd p k hk i e
  refine V.readings (B.frame e) hf ((P.lift h).cont_off_zero _) ?_ x u hu hx hr
  intro y f sol hy h₁ hw
  let O := P.observe hf sol hy h₁ hw
  obtain ⟨z,hz,H⟩ := route.reports e O
  refine ⟨z,hz,?_⟩
  rcases H _ (P.turn hf sol hy h₁ hw z) with h'|⟨hz',h'⟩|h'
  · exact Or.inl h'
  · refine Or.inr (Or.inl ⟨hz',fun t ht he => ?_⟩)
    rw [P.angular hf sol hy h₁ hw t ht.le]
    exact mul_neg_of_pos_of_neg (O.pos _ ht.le) (h' t ht he)
  refine Or.inr (Or.inr (fun t ht => ?_))
  exact (P.gain_eq h _ (f t) (P.stays hf sol hy hw ht)).trans (mul_eq_zero_of_right _ (h' t ht))

theorem test_le (D : Frame e K) (n : ℕ) : D.S.q n ≤ 1 := by
  have h₁ : D.S.q n ≤ 1/D.R^(D.T n+1) :=
    Angle.scale_bound zero_lt_one le_rfl (by linarith [D.large]) e _
  exact h₁.trans (div_le_self zero_le_one (one_le_pow₀ (by linarith [D.large])))

set_option maxHeartbeats 900000 in
include route hf in
theorem selected (n : ℕ) (hn : ¬ Rates.Universal.U e n) :
    ∃ x z, radius x ^ 2 = (B.frame e).S.q n ∧
    ∀ u, ODE.Solves (P.sphere h hv hd p k hk i e).field x u →
      ∃ σ, Chart (P.sphere h hv hd p k hk i e).law (B.frame e) b n u
        ((P.sphere h hv hd p k hk i e).law.phase u z) σ := by
  obtain ⟨v,z,hz,H⟩ := route.selected e n hn
  obtain ⟨x,hw,hv',hs⟩ := sample v ((B.frame e).S.pos n)
  refine ⟨x,z,hs,fun u hu => ?_⟩
  have hx : x ≠ 0 := fun he => hw (by simp [he,vertical,coord])
  have hr : radius x ≤ 1 := by nlinarith [test_le (B.frame e) n]
  let O := P.observe hf hu hx hr hw
  have hv₀ : O.v 0 = v := by change point (u 0) = v; rw [hu.1,hv']
  have hs₀ : O.s 0 = (B.frame e).S.q n := by change radius (u 0)^2 = _; rw [hu.1,hs]
  obtain ⟨σ,pass⟩ := H O hv₀ hs₀ _ (P.turn hf hu hx hr hw z)
  refine ⟨σ,by rw [Law.phase_zero]; exact hz,?_,pass.cont,?_,pass.duration⟩
  · intro j t ht he
    rw [P.angular hf hu hx hr hw t ht.le]
    exact mul_pos (O.pos _ ht.le) (pass.crossing j t ht he)
  intro t ht hband
  obtain ⟨hz',V,Ψ,d,y,hV,hΨ,Hσ⟩ := pass.velocity t ht hband
  refine ⟨delay l (point (u t)),V,Ψ,d,y,hz',hV,hΨ,?_⟩
  rw [delay_eq l (P.stays hf hu hx hw ht.le)]
  convert Hσ using 1
  simp only [O,observe,Sphere.law,sphere,mul_assoc]

end Patch
end Stability.Radial.Lift
