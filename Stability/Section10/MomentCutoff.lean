import Stability.Section10.MomentArcs

/-! # Construction of the modified trajectories

Truncate the perturbation in the full centered space, leaving the
diagonal scalar equations unchanged. A bounded reference field gives
a uniform bound on the speed of the base coordinate. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Set Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {f : ι → Poly ι}

theorem modified_forward {F : Space ι D → Space ι D}
    (hl : LocallyLipschitz F) (hz : F 0 = 0)
    (hs : ∀ z i, (F z).2 i = -rate i * z.2 i)
    {B : ℝ} (hb : ∀ z, ‖(F z).1‖ ≤ B) (p : Space ι D) :
    ∃ γ : ℝ → Space ι D, γ 0 = p ∧ ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t := by
  let Φ := LocalFlow.evolution_lip hl hz
  have hp := (norm_nonneg _).trans (hb p)
  refine ⟨Φ.run p,Φ.start p,fun t ht => LocalFlow.solves_lip hl ?_⟩
  change Φ.live p t
  apply Evolution.live_of_finite_bound (R := ‖p‖ + B*t) ht
  intro s hs' h
  obtain ⟨γ,hγ⟩ := (show LocalFlow.Live F p s from h)
  change ‖LocalFlow.run F p s‖ ≤ _
  rw [hγ.value hl,Prod.norm_def]
  have hv := arc_error_of_diagonal hs hγ hs'.1 (right_mem_Icc.mpr hs'.1)
  refine max_le ?_ (hv.trans ((norm_snd_le p).trans (le_add_of_nonneg_right (by positivity))))
  let y := fun r => (γ r).1
  let y' := fun r => (F (γ r)).1
  have hd : ∀ r ∈ Icc 0 s, HasDerivWithinAt y (y' r) (Icc 0 s) r := by
    intro r hr
    have hh := hγ.solve r (by rwa [uIcc_of_le hs'.1])
    exact ((ContinuousLinearMap.fst ℝ (ι → ℝ) (Higher ι D → ℝ)).hasFDerivAt.comp_hasDerivAt r hh).hasDerivWithinAt
  have hu := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun r _ => hb (γ r)) s
    (right_mem_Icc.mpr hs'.1)
  simp only [y,hγ.start,sub_zero] at hu
  calc
    _ ≤ ‖(γ s).1-p.1‖ + ‖p.1‖ := norm_le_norm_sub_add _ _
    _ ≤ B*t + ‖p‖ := add_le_add (hu.trans (mul_le_mul_of_nonneg_left hs'.2 hp)) (norm_fst_le _)
    _ = _ := add_comm _ _

def truncated (b : ContDiffBump (0 : Space ι D)) (f : ι → Poly ι) (z : Space ι D) :=
  b z • ((diagonal (value f) z).1 - original f z.1)

theorem truncated_bound (b : ContDiffBump (0 : Space ι D)) (hf : ∀ i, (f i).totalDegree ≤ D)
    (z : Space ι D) :
    ‖truncated b f z‖ ≤ bound D f * (1 + b.rOut^(D-2)) * ‖z.2‖ := by
  have hr := b.rOut_pos
  have hk := bound_nonneg D f
  by_cases hh : b.rOut ≤ ‖z‖
  · rw [truncated,b.zero_of_le_dist (by simpa using hh),zero_smul,norm_zero]
    positivity
  rw [truncated,norm_smul,Real.norm_of_nonneg b.nonneg]
  refine (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans ((estimate hf z).trans ?_)
  rw [mul_right_comm (bound D f)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans
      (not_le.mp hh).le) _)) hk) (norm_nonneg _)


theorem modified (hf : ∀ i, (f i).totalDegree ≤ D) (h₀ : original f 0 = 0)
    {g : (ι → ℝ) → ι → ℝ} (hg : ContDiff ℝ 1 g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    {R : ℝ} (hr : 0 < R) (ha : ∀ x, ‖x‖ < R → g x = original f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Space ι D, ∃ (x h : ℝ → ι → ℝ) (c : ℝ → Higher ι D → ℝ),
      x 0 = u.1 ∧ (∀ t, 0 ≤ t → HasDerivAt x (g (x t) + h t) t) ∧
      (∀ t, 0 ≤ t → ‖h t‖ ≤ K * ‖u.2‖ * exp (-2*t)) ∧
      (∀ t, 0 ≤ t → ‖c t‖ ≤ ‖u.2‖ * exp (-2*t)) ∧
      ((∀ t, 0 ≤ t → ‖(x t,c t)‖ < R) →
        ODE.Solves (diagonal (value f)) u (fun t => (x t,c t))) := by
  let b : ContDiffBump (0 : Space ι D) := ⟨R,2*R,hr,by linarith⟩
  let K := bound D f * (1 + b.rOut^(D-2))
  have hk : 0 ≤ K := by
    have := bound_nonneg D f
    have := b.rOut_pos
    unfold K
    positivity
  let F : Space ι D → Space ι D := fun z =>
    (g z.1 + truncated b f z, (diagonal (value f) z).2)
  have hl : ContDiff ℝ 1 F := by
    have hd := diagonal_smooth (D := D) f
    exact ((hg.comp contDiff_fst).add (b.contDiff.smul
      (hd.fst.sub ((smooth f).comp contDiff_fst)))).prodMk hd.snd
  have he (z : Space ι D) (hz : ‖z‖ < R) : F z = diagonal (value f) z := by
    have hu : b z = 1 := b.one_of_mem_closedBall (by simpa [b] using hz.le)
    refine Prod.ext ?_ rfl
    change g z.1 + truncated b f z = _
    rw [ha _ ((norm_fst_le z).trans_lt hz),truncated,hu,one_smul,add_comm,sub_add_cancel]
  have hz : F 0 = 0 := (he 0 (by simpa using hr)).trans (diagonal_zero hf h₀)
  have hc : Tracking.Centered g F rate := by
    refine ⟨fun x => ?_,fun _ _ => rfl,fun i => by linarith [rate_ge i]⟩
    simp [F,truncated,(centered hf).graph]
  have hu (z : Space ι D) : ‖(F z).1‖ ≤ B + K * b.rOut := by
    refine (norm_add_le _ _).trans (add_le_add (hb _) ?_)
    by_cases hh : b.rOut ≤ ‖z‖
    · rw [truncated,b.zero_of_le_dist (by simpa using hh),zero_smul,norm_zero]
      exact mul_nonneg hk b.rOut_pos.le
    exact (truncated_bound b hf z).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le z).trans (not_le.mp hh).le) hk)
  refine ⟨K,hk,fun u => ?_⟩
  obtain ⟨γ,hγ,hd⟩ := modified_forward hl.locallyLipschitz hz hc.diagonal hu u
  have hsol : ODE.Solves F u γ := ⟨hγ,fun t ht => (hd t ht).hasDerivWithinAt⟩
  have hdec (t : ℝ) (ht : 0 ≤ t) : ‖(γ t).2‖ ≤ ‖u.2‖ * exp (-2*t) := by
    rw [mul_comm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro m
    rw [hc.coordinates hsol m ht,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (rate_ge m)) ht)) (norm_le_pi_norm _ _) (norm_nonneg _) (exp_pos _).le
  refine ⟨fun t => (γ t).1,fun t => truncated b f (γ t),fun t => (γ t).2,
    congrArg Prod.fst hγ,?_,?_,hdec,?_⟩
  · intro t ht
    exact (ContinuousLinearMap.fst ℝ (ι → ℝ) (Higher ι D → ℝ)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  · intro t ht
    rw [mul_assoc]
    exact (truncated_bound b hf _).trans (mul_le_mul_of_nonneg_left (hdec _ ht) hk)
  · intro h
    refine ⟨hγ,fun t ht => ?_⟩
    have hh := hd t ht
    rw [he _ (h t ht)] at hh
    exact hh.hasDerivWithinAt


def reference (b : ContDiffBump (0 : ι → ℝ)) (f : ι → Poly ι) (x : ι → ℝ) :=
  b x • original f x

omit [DecidableEq ι] in
theorem reference_bounded (b : ContDiffBump (0 : ι → ℝ)) (f : ι → Poly ι) :
    ∃ B : ℝ, ∀ x, ‖reference b f x‖ ≤ B := by
  have hc : ContDiff ℝ 1 (reference b f) := b.contDiff.smul (smooth f)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ι → ℝ) b.rOut).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  refine ⟨max 0 B,fun x => ?_⟩
  by_cases hh : b.rOut ≤ ‖x‖
  · rw [reference,b.zero_of_le_dist (by simpa using hh),zero_smul,norm_zero]
    exact le_max_left _ _
  exact (hB x (by simpa using (not_le.mp hh).le)).trans (le_max_right _ _)

/-- The only external flow data are for the base equation cut off by
a smooth bump. No flow data for the lift are needed. -/
theorem cutoff_of_reference (hf : ∀ i, (f i).totalDegree ≤ D) (h₀ : original f 0 = 0)
    (b : ContDiffBump (0 : ι → ℝ)) (G : ℝ × (ι → ℝ) → ι → ℝ)
    {l : ℝ} (hl : l < 1)
    (hstart : ∀ p, G (0,p) = p)
    (hgroup : ∀ s t p, G (s,G (t,p)) = G (s+t,p))
    (hspace : ∀ s p q, dist (G (s,p)) (G (s,q)) ≤ exp (l*|s|) * dist p q)
    (hvelocity : ∀ p, HasDerivAt (fun t => G (t,p)) (reference b f p) 0) :
    Nonempty (Tracking.Cutoff (original f) (diagonal (D := D) (value f))) := by
  have hg : ContDiff ℝ 1 (reference b f) := b.contDiff.smul (smooth f)
  obtain ⟨B,hb⟩ := reference_bounded b f
  have ha (x : ι → ℝ) (hx : ‖x‖ < b.rIn) : reference b f x = original f x := by
    rw [reference,b.one_of_mem_closedBall (by simpa using hx.le),one_smul]
  obtain ⟨K,hK,hmod⟩ := modified hf h₀ hg hb b.rIn_pos ha
  refine ⟨⟨reference b f,G,l,K,b.rIn,hl,hK,b.rIn_pos,
    (diagonal_smooth f).locallyLipschitz,hg.locallyLipschitz,ha,?_,
    hgroup,hspace,hvelocity,hmod⟩⟩
  intro p
  refine ⟨hstart p,fun t _ => ?_⟩
  have hd : HasDerivAt (fun u => G (u,G (t,p))) (reference b f (G (t,p))) (t-t) := by
    rw [sub_self]
    exact hvelocity _
  have hu := hd.scomp (h := fun u => u - t) t ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def,hgroup] using hu.hasDerivWithinAt (s := Ici 0)

end Stability.Moments.Polynomial
