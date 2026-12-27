import Stability.Section10.TrackingSlope

/-! # Reference orbits for a Lipschitz flow

A Dini derivative comparison gives the same exponential tail bound
without differentiating the flow with respect to its initial point. -/
noncomputable section
namespace Stability.Tracking
open Real Filter Set Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M r l : ℝ} {G : ℝ × E → E} {g : E → E} {x h : ℝ → E}

variable (hl : l < 1) (hM : 0 ≤ M)
    (hz : ∀ p, G (0,p) = p)
    (hg : ∀ s t p, G (s, G (t,p)) = G (s+t,p))
    (hs : ∀ s p q, dist (G (s,p)) (G (s,q)) ≤ exp (l*|s|) * dist p q)
    (hf : ∀ p, HasDerivAt (fun t => G (t,p)) (g p) 0)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (g (x t) + h t) t)
    (hh : ∀ t, 0 ≤ t → ‖h t‖ ≤ M * exp (-2*t))

include hl hM hz hg hs hf hx hh

theorem pull_tail
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (pull G x a) (pull G x b) ≤ M / (2-l) * exp (-(2-l)*a) := by
  let r := 2-l
  have hr : 0 < r := by unfold r; linarith
  let B (t : ℝ) := M / r * (exp (-r*a) - exp (-r*t))
  have db (t : ℝ) : HasDerivAt B (M * exp (-r*t)) t := by
    have he := ((hasDerivAt_id' t).const_mul (-r)).exp
    convert (he.const_sub (exp (-r*a))).const_mul (M/r) using 1
    field_simp
  let y := pull G x
  have h₁ : ContinuousOn (fun t => dist (y t) (y a)) (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact ((pull_local hz hg hs hf (hx t (ha.trans ht.1))).1.dist
      continuousAt_const)
  rw [dist_comm]
  have h₂ : dist (y b) (y a) ≤ B b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun t => M*exp (-r*t))
      h₁ (by simp [B]) (fun t _ => (db t).continuousAt.continuousWithinAt)
      (fun t _ => (db t).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
    intro t ht c hc
    have hp := ha.trans ht.1
    apply (pull_local hz hg hs hf (hx t hp)).2
    apply lt_of_le_of_lt _ hc
    refine (mul_le_mul_of_nonneg_left (hh t hp) (exp_pos _).le).trans_eq ?_
    rw [abs_of_nonneg hp,mul_left_comm,← exp_add]
    unfold r
    ring_nf
  exact h₂.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le)
    (div_nonneg hM hr.le))

theorem lipschitz_perturbation [CompleteSpace E] :
    ∃ p, dist (x 0) p ≤ M/(2-l) ∧
      (∀ t, 0 ≤ t → dist (x t) (G (t,p)) ≤ M/(2-l) * exp (-(2-2*l)*t)) ∧
      Tendsto (fun t => dist (x t) (G (t,p))) atTop (𝓝 0) := by
  let y := pull G x
  have ht := fun {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) => pull_tail hl hM hz hg hs hf hx hh ha hb
  have hc : CauchySeq (fun i : ℕ => y i) :=
    cauchySeq_of_le_tendsto_0' (fun i => M/(2-l) * exp (-(2-l)*(i:ℝ)))
      (fun i j hij => ht (by positivity) (by exact_mod_cast hij))
      ((exp_decay _ (by linarith : 0 < 2-l)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  have hlim (a : ℝ) (ha : 0 ≤ a) : dist (y a) p ≤ M/(2-l)*exp (-(2-l)*a) := by
    refine le_of_tendsto (tendsto_const_nhds.dist hp) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with i hi
    exact ht ha hi
  have he (t : ℝ) (ht : 0 ≤ t) :
      dist (x t) (G (t,p)) ≤ M/(2-l) * exp (-(2-2*l)*t) := by
    have h := (hs t (y t) p).trans (mul_le_mul_of_nonneg_left (hlim t ht) (exp_pos _).le)
    rw [show G (t,y t) = x t by simp [y,pull,hg,hz],abs_of_nonneg ht,mul_left_comm,
      ← exp_add] at h
    convert h using 1
    ring_nf
  refine ⟨p,by simpa [y,pull,hz] using hlim 0 le_rfl,he,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_decay _ (by linarith : 0 < 2-2*l)) (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop 0).mono he)

end Stability.Tracking
