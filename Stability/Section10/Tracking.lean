import Stability.Section03.LSComparison

/-! ## Tracking in the centered coordinates of Theorem 10.1

The assumptions are on the modified flow and the derivative of the
backward transported point. No convergence of that point is assumed. -/
noncomputable section
namespace Stability.Tracking
open Real Filter Set Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M r : ℝ} {y v : ℝ → E}

theorem tail_bound (hr : 0 < r) (hM : 0 ≤ M)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (v t) t)
    (hv : ∀ t, 0 ≤ t → ‖v t‖ ≤ M * exp (-r*t))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (y a) (y b) ≤ M / r * exp (-r*a) := by
  let B (t : ℝ) := M / r * (exp (-r*a) - exp (-r*t))
  have db (t : ℝ) : HasDerivAt B (M * exp (-r*t)) t := by
    have he := ((hasDerivAt_id' t).const_mul (-r)).exp
    convert (he.const_sub (exp (-r*a))).const_mul (M/r) using 1
    field_simp
  have dy (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun t => y t - y a) (v x) x := (hd x (ha.trans hx)).sub_const _
  have h : ‖y b - y a‖ ≤ B b :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t => y t - y a) (a := a) (b := b) (f' := v)
      (fun x hx => (dy x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (dy x hx.1).hasDerivWithinAt)
      (by simp [B]) db (fun x hx => hv x (ha.trans hx.1)) (right_mem_Icc.mpr hab)
  rw [dist_comm,dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by positivity))

theorem exp_decay (M : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ => M * exp (-r*t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -r*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
  simpa using (tendsto_exp_atBot.comp h).const_mul M

variable [CompleteSpace E]

theorem limit (hr : 0 < r) (hM : 0 ≤ M)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (v t) t)
    (hv : ∀ t, 0 ≤ t → ‖v t‖ ≤ M * exp (-r*t)) :
    ∃ p : E, ∀ a : ℝ, 0 ≤ a → dist (y a) p ≤ M/r * exp (-r*a) := by
  have hc : CauchySeq (fun i : ℕ => y i) :=
    cauchySeq_of_le_tendsto_0' (fun i => M/r * exp (-r*(i:ℝ)))
      (fun i j hij => tail_bound hr hM hd hv (by positivity) (by exact_mod_cast hij))
      ((exp_decay _ hr).comp tendsto_natCast_atTop_atTop)
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p,fun a ha => le_of_tendsto (tendsto_const_nhds.dist hp) ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with i hi
  exact tail_bound hr hM hd hv ha hi

/-- Here M is the perturbation bound K times the initial moment error. -/
theorem tracking {l : ℝ} (hl : l < 1) (hM : 0 ≤ M)
    (G : ℝ → E → E) (x : ℝ → E)
    (hz : ∀ p, G 0 p = p)
    (hi : ∀ t, 0 ≤ t → G t (G (-t) (x t)) = x t)
    (hg : ∀ t, 0 ≤ t → ∀ p q, dist (G t p) (G t q) ≤ exp (l*t) * dist p q)
    (hd : ∀ t, 0 ≤ t → HasDerivAt (fun u => G (-u) (x u)) (v t) t)
    (hv : ∀ t, 0 ≤ t → ‖v t‖ ≤ M * exp (-(2-l)*t)) :
    ∃ p, dist (x 0) p ≤ M/(2-l) ∧
      (∀ t, 0 ≤ t → dist (x t) (G t p) ≤ M/(2-l) * exp (-(2-2*l)*t)) ∧
      Tendsto (fun t => dist (x t) (G t p)) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := limit (by linarith : 0 < 2-l) hM hd hv
  have he (t : ℝ) (ht : 0 ≤ t) :
      dist (x t) (G t p) ≤ M/(2-l) * exp (-(2-2*l)*t) := by
    calc
      _ = dist (G t (G (-t) (x t))) (G t p) := by rw [hi t ht]
      _ ≤ _ := hg t ht _ _
      _ ≤ exp (l*t) * (M/(2-l) * exp (-(2-l)*t)) :=
        mul_le_mul_of_nonneg_left (hp t ht) (exp_pos _).le
      _ = _ := by rw [mul_left_comm,← exp_add]; ring_nf
  refine ⟨p,by simpa [hz] using hp 0 le_rfl,he,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_decay _ (by linarith : 0 < 2-2*l)) (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop 0).mono he)

/-- Pull a perturbed solution back along the reference flow. The spatial
Lipschitz bound alone controls the derivative in the error direction. -/
theorem perturbation {l : ℝ} (hl : l < 1) (hM : 0 ≤ M)
    (G : ℝ × E → E) (g : E → E) (x h : ℝ → E)
    (hz : ∀ p, G (0,p) = p)
    (hg : ∀ s t p, G (s, G (t,p)) = G (s+t,p))
    (hs : ∀ s p q, dist (G (s,p)) (G (s,q)) ≤ exp (l*|s|) * dist p q)
    (hG : Differentiable ℝ G)
    (hf : ∀ p, HasDerivAt (fun t => G (t,p)) (g p) 0)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (g (x t) + h t) t)
    (hh : ∀ t, 0 ≤ t → ‖h t‖ ≤ M * exp (-2*t)) :
    ∃ p, dist (x 0) p ≤ M/(2-l) ∧
      (∀ t, 0 ≤ t → dist (x t) (G (t,p)) ≤ M/(2-l) * exp (-(2-2*l)*t)) ∧
      Tendsto (fun t => dist (x t) (G (t,p))) atTop (𝓝 0) := by
  let D := fun t => fderiv ℝ G (-t,x t)
  have hd (t : ℝ) : HasFDerivAt G (D t) (-t,x t) := (hG _).hasFDerivAt
  refine tracking (v := fun t => D t (0,h t)) hl hM (fun s p => G (s,p)) x hz
    (fun t _ => by rw [hg,add_neg_cancel,hz])
    (fun t ht p q => by simpa [abs_of_nonneg ht] using hs t p q) ?_ ?_
  · intro t ht
    have he := Pulses.flow_tangent (hd t) (hz _) (hf _)
      (Eventually.of_forall (fun u => hg _ u _))
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
    simpa using Pulses.transported_derivative hneg (hx t ht) (hd t) he
  intro t ht
  have he : HasDerivAt (fun u : ℝ => G (-t, x t + u • h t)) (D t (0,h t)) 0 := by
    have he₀ : HasDerivAt (fun u : ℝ => x t + u • h t) (h t) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (h t)).const_add (x t)
    have hd' : HasFDerivAt G (D t) (-t,x t + (0:ℝ) • h t) := by simpa using hd t
    exact hd'.comp_hasDerivAt _ ((hasDerivAt_const (0:ℝ) (-t)).prodMk he₀)
  calc
    _ ≤ exp (l*t) * ‖h t‖ := by
      apply he.le_of_lip' (by positivity)
      refine Eventually.of_forall fun u => ?_
      simpa [dist_eq_norm,abs_of_nonneg ht,norm_smul,mul_assoc,mul_comm,mul_left_comm]
        using hs (-t) (x t + u • h t) (x t)
    _ ≤ exp (l*t) * (M * exp (-2*t)) := mul_le_mul_of_nonneg_left (hh t ht) (exp_pos _).le
    _ = _ := by rw [mul_left_comm,← exp_add]; ring_nf

end Stability.Tracking
