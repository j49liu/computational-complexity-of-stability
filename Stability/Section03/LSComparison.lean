import Stability.Section03.LSKernel

/-! Section 3, comparing a short noisy interval with the corresponding
single-generator flow. We differentiate the flow with the remaining
time as parameter, so the error estimate uses its state derivative
rather than the exponential of a large Lipschitz constant. -/
noncomputable section
namespace Stability.Pulses
open Real Filter Set MeasureTheory intervalIntegral Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Φ : ℝ × E → E} {s : ℝ} {z w : E} {D : (ℝ × E) →L[ℝ] E}

/-- Differentiate the flow law at zero elapsed time, at a fixed point
of the reference trajectory. Only a local flow law is required. -/
theorem flow_tangent (hd : HasFDerivAt Φ D (s,z))
    (h₀ : Φ (0,z) = z) (hv : HasDerivAt (fun t => Φ (t,z)) w 0)
    (hadd : ∀ᶠ t in 𝓝 (0:ℝ), Φ (s,Φ (t,z)) = Φ (s+t,z)) :
    D (0,w) = D (1,0) := by
  have hl : HasDerivAt (fun t => Φ (s,Φ (t,z))) (D (0,w)) 0 := by
    have h := (hasDerivAt_const (0:ℝ) s).prodMk hv
    have hd' : HasFDerivAt Φ D (s,Φ (0,z)) := by rwa [h₀]
    exact hd'.comp_hasDerivAt _ h
  have hr : HasDerivAt (fun t => Φ (s+t,z)) (D (1,0)) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).const_add s).prodMk (hasDerivAt_const (0:ℝ) z)
    have hd' : HasFDerivAt Φ D (s+0,z) := by rwa [add_zero]
    exact hd'.comp_hasDerivAt _ h
  exact (hl.congr_of_eventuallyEq (show (fun t => Φ (s+t,z)) =ᶠ[𝓝 (0:ℝ)]
    (fun t => Φ (s,Φ (t,z))) from EventuallyEq.symm hadd)).unique hr

theorem transported_derivative {u : ℝ → ℝ} {x : ℝ → E} {t r : ℝ} {v : E}
    (hu : HasDerivAt u (-r) t) (hx : HasDerivAt x v t)
    (hd : HasFDerivAt Φ D (u t,x t)) (hflow : D (0,w) = D (1,0)) :
    HasDerivAt (fun t => Φ (u t,x t)) (D (0,v - r • w)) t := by
  have h : D (0,v - r • w) = D (-r,v) := by
    rw [show ((0,v - r • w) : ℝ × E) = (0,v) - r • ((0,w) : ℝ × E) by
      ext <;> simp, map_sub, map_smul, hflow, ← map_smul, ← map_sub]
    congr 1
    ext <;> simp
  rw [h]
  exact hd.comp_hasDerivAt _ (hu.prodMk hx)

def remaining (k : ℝ → ℝ) (b t : ℝ) := ∫ r in t..b, k r

theorem transported_bound {k : ℝ → ℝ} {a b L δ : ℝ} {x v w : ℝ → E}
    (hk : Continuous k) (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
    (hpert : ∀ t ∈ Icc a b, ‖v t - k t • w t‖ ≤ δ)
    (hzero : Φ (0,x b) = x b)
    (dΦ : ℝ → (ℝ × E) →L[ℝ] E)
    (hd : ∀ t ∈ Icc a b, HasFDerivAt Φ (dΦ t) (remaining k b t,x t))
    (hflow : ∀ t ∈ Icc a b, dΦ t (0,w t) = dΦ t (1,0))
    (hL : ∀ t ∈ Icc a b, ‖dΦ t‖ ≤ L) :
    ‖x b - Φ (remaining k b a,x a)‖ ≤ L * δ * (b - a) := by
  let g := fun t => Φ (remaining k b t,x t)
  let g' := fun t => dΦ t (0,v t - k t • w t)
  have hg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt g (g' t) (Icc a b) t := by
    have hu : HasDerivAt (remaining k b) (-k t) t := integral_hasDerivAt_left
      (hk.intervalIntegrable t b) hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
    exact (transported_derivative hu (hx t ht) (hd t ht) (hflow t ht)).hasDerivWithinAt
  have bound (t : ℝ) (ht : t ∈ Ico a b) : ‖g' t‖ ≤ L * δ := by
    have ht' := Ico_subset_Icc_self ht
    have h := hL t ht'
    apply ((dΦ t).le_opNorm _).trans
    refine mul_le_mul h ?_ (norm_nonneg _) ((norm_nonneg _).trans h)
    simpa [Prod.norm_def] using hpert t ht'
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hg bound b (right_mem_Icc.mpr hab)
  have hg' : g b = x b := by simpa [g,remaining] using hzero
  rwa [hg'] at h


/-- The duration of the retained operation differs from 2π by at
most a fixed multiple of T⁻ᴺ. This constant is uniform also in N. -/
theorem slot_duration {l u α : ℝ} (hl : 0 < l) (hl' : l < α)
    (hu' : α < u) (hu : u < 2 * π) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ N,
      let s := remaining (kernel T N α) u l
      0 ≤ s ∧ s ≤ 2*π ∧ 2*π-s ≤ C/T^N := by
  obtain ⟨A,hA,htail⟩ := kernel_tail hl hl' hu' hu
  refine ⟨2*π*A,by positivity,fun T hT N => ?_⟩
  let K := kernel T N α
  let d := A/T^N
  have hd : 0 ≤ d := by unfold d; positivity
  have hi (a b : ℝ) : IntervalIntegrable K volume a b :=
    (kernel_continuous hT N α).intervalIntegrable _ _
  have hn (a b : ℝ) (ha : a ≤ b) : 0 ≤ ∫ θ in a..b, K θ :=
    integral_nonneg_of_forall ha (fun _ => (kernel_pos hT).le)
  have hab := hl'.trans hu'
  have hs : (∫ θ in 0..l, K θ) + (∫ θ in l..u, K θ) + (∫ θ in u..2*π, K θ) = 2*π := by
    rw [integral_add_adjacent_intervals (hi _ _) (hi _ _),
      integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    exact kernel_integral hT _ _
  have bound {a b : ℝ} (ha : a ≤ b) (hsub : Icc a b ⊆ Icc 0 (2 * π) \ Ioo l u) :
      (∫ θ in a..b, K θ) ≤ (b-a)*d := by
    have hm := intervalIntegral.integral_mono_on ha (hi a b)
      (intervalIntegrable_const (c := d)) (fun θ hθ => htail θ (hsub hθ) T hT N)
    simpa using hm
  have h₁ := bound hl.le (fun _ h => ⟨⟨h.1,h.2.trans (hab.trans hu).le⟩,fun h' => h'.1.not_ge h.2⟩)
  have h₂ := bound hu.le (fun _ h => ⟨⟨(hl.trans hab).le.trans h.1,h.2⟩,fun h' => h'.2.not_ge h.1⟩)
  refine ⟨hn l u hab.le,?_,?_⟩
  · change (∫ θ in l..u, K θ) ≤ 2*π
    linarith [hn 0 l hl.le,hn u _ hu.le]
  · rw [mul_div_assoc]
    change 2*π - (∫ θ in l..u, K θ) ≤ 2*π*d
    linarith [mul_le_mul_of_nonneg_right hab.le hd]

/-- Error of one isolated operation. The first summand bounds the
effect of omitted pulses. The second accounts for the deficit in
elapsed time. -/
theorem slot_comparison {α a b L δ T M C : ℝ} {N : ℕ} {x v w : ℝ → E}
    (hT : 0 < T) (hab : a ≤ b) (hshort : b-a ≤ 2*π)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
    (hpert : ∀ t ∈ Icc a b, ‖v t - kernel T N α t • w t‖ ≤ δ)
    (hzero : Φ (0,x b) = x b)
    (dΦ : ℝ → (ℝ × E) →L[ℝ] E)
    (hd : ∀ t ∈ Icc a b, HasFDerivAt Φ (dΦ t) (remaining (kernel T N α) b t,x t))
    (hflow : ∀ t ∈ Icc a b, dΦ t (0,w t) = dΦ t (1,0))
    (hL : ∀ t ∈ Icc a b, ‖dΦ t‖ ≤ L)
    (hM : 0 ≤ M)
    (htime : ∀ s ∈ Icc (0:ℝ) (2*π), ‖Φ (s,x a) - Φ (2*π,x a)‖ ≤ M * (2*π-s))
    (hdur : let s := remaining (kernel T N α) b a
            0 ≤ s ∧ s ≤ 2*π ∧ 2*π - s ≤ C/T^N) :
    ‖x b - Φ (2*π,x a)‖ ≤ L*δ*(2*π) + M*(C/T^N) := by
  have ht := transported_bound (kernel_continuous hT N α) hab hx hpert hzero dΦ hd hflow hL
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hn : 0 ≤ L*δ := mul_nonneg ((norm_nonneg _).trans (hL a ha))
    ((norm_nonneg _).trans (hpert a ha))
  let s := remaining (kernel T N α) b a
  have hm := htime s ⟨hdur.1,hdur.2.1⟩
  have hi := dist_triangle (x b) (Φ (s,x a)) (Φ (2*π,x a))
  simp only [dist_eq_norm] at hi
  exact hi.trans (add_le_add (ht.trans (mul_le_mul_of_nonneg_left hshort hn))
    (hm.trans (mul_le_mul_of_nonneg_left hdur.2.2 hM)))

omit [NormedSpace ℝ E] in
/-- Finite composition only costs a power of the Lipschitz bound.
Here x is the perturbed sequence and y is the sequence of exact
generator flows. -/
theorem finite_composition {n : ℕ} {x y : ℕ → E} {L δ : ℝ} {F : ℕ → E → E}
    (hL : 1 ≤ L) (hδ : 0 ≤ δ) (h₀ : x 0 = y 0)
    (hy : ∀ i < n, y (i+1) = F i (y i))
    (hx : ∀ i < n, ‖x (i+1) - F i (x i)‖ ≤ δ)
    (hl : ∀ i < n, ‖F i (x i) - F i (y i)‖ ≤ L * ‖x i - y i‖) :
    ‖x n - y n‖ ≤ n * L^n * δ := by
  have hpos : 0 ≤ L := by linarith
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have h := ih (fun i hi => hy i (by omega)) (fun i hi => hx i (by omega))
      (fun i hi => hl i (by omega))
    have ht := dist_triangle (x (n+1)) (F n (x n)) (F n (y n))
    simp only [dist_eq_norm] at ht
    rw [hy n (by omega)]
    calc
      _ ≤ δ + L * (n * L^n * δ) := ht.trans
        (add_le_add (hx n (by omega)) ((hl n (by omega)).trans (mul_le_mul_of_nonneg_left h hpos)))
      _ ≤ L^(n+1) * δ + L * (n * L^n * δ) :=
        add_le_add (le_mul_of_one_le_left hδ (one_le_pow₀ hL)) le_rfl
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

end Stability.Pulses
