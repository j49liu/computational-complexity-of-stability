import Stability.Section06.PeriodChartVertex
import Stability.Section06.PeriodChartWalk

/-! A closed solution segment gives a smooth scaled arc even at
its endpoints. The auxiliary clock stays in the segment on the
entire real line, so no extension of the given solution is needed. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Realized
open Real Set Routing.Cross

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
  {n : Realized d K T L} {p : U → Z} {a b : ℝ} {γ : ℝ → U}

theorem closed_arc (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt γ (eval n.G (γ t)) t)
    (hm : MapsTo γ (Icc a b) K) :
    ∃ τ : ℝ → ℝ, τ 0 = a ∧ τ 1 = b ∧ (∀ s, τ s ∈ Icc a b) ∧ n.Arc (γ ∘ τ) := by
  let τ (s : ℝ) := a + (b-a) * sin (π/2*s)^2
  have ht (s) : τ s ∈ Icc a b := by
    have hp := sub_nonneg.mpr hab
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg _)),
      by unfold τ; linarith [mul_le_mul_of_nonneg_left (sin_sq_le_one (π/2*s)) hp]⟩
  have hτ : ContDiff ℝ (1+1 : WithTop ℕ∞) τ := by unfold τ; fun_prop
  have hd (s) : HasDerivAt (γ ∘ τ) (deriv τ s • eval n.G ((γ ∘ τ) s)) s :=
    (hg _ (ht s)).scomp s ((hτ.differentiable (by norm_num) s).hasDerivAt)
  have hc := smooth_orbit isOpen_univ hτ.deriv'.contDiffOn (fun s _ => hd s)
  exact ⟨τ,by simp [τ],by simp [τ,sin_pi_div_two],ht,fun s _ => hm (ht s),
    fun s _ => hc.contDiffAt (by simp),deriv τ,fun s _ => hd s⟩

theorem Tracks.constant_on_segment (ht : n.Tracks p) (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt γ (eval n.G (γ t)) t)
    {z : Z} (hm : MapsTo γ (Icc a b) (Constant p z K)) (w : Actions) :
    n.codes p w (γ a) = n.codes p w (γ b) := by
  obtain ⟨τ,h₀,h₁,hs,ha⟩ := closed_arc hab hg (fun t h => (hm h).1)
  have h := ht.frozen ha (fun t _ => (hm (hs t)).2.trans (hm (hs 0)).2.symm)
  simp only [Function.comp_apply,h₀,h₁] at h
  rw [codes,codes,h]

end Stability.Period.Routing.Chart.Realized
