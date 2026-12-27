import Mathlib

/-!
# The protected radial interval

On a ray-free part of an authentic computation write b = log r - λθ and let σ
be the chart time. At each crossing b jumps up by w = 2πλ. On the protected
interval the chart speed has a positive lower bound, and the logarithmic
loss has an upper bound. The estimates below use real time only within an
individual passage. No progress assumption is needed outside the interval.
-/
namespace Stability.Barrier

open Real Set Filter Topology

noncomputable def floorLevel (Q δ : ℝ) : ℝ := log Q / 2 - δ / 8

variable {Q δ w L v D : ℝ}

/-- Throughout the band, every possible principal angle puts the squared
radius inside the region where the test at B admits the passage. -/
theorem in_test {r b : ℝ} (hr : 0 < r) (hQ : 0 < Q) (hδ : 0 < δ)
    (hw : w < δ / 100) (ha : log r - b ∈ Icc 0 w)
    (hb : b ∈ Icc (floorLevel Q δ) (floorLevel Q δ + w)) :
    |r ^ 2 / Q - 1| < δ / 2 := by
  have hpos : 0 < r ^ 2 / Q := by positivity
  have he : log (r ^ 2 / Q) = 2 * log r - log Q := by
    rw [log_div (by positivity) hQ.ne', log_pow]
    norm_num
  unfold floorLevel at hb
  rw [abs_lt]
  constructor
  · linarith [log_le_sub_one_of_pos hpos, hb.1, ha.1]
  · have ht : r ^ 2 / Q < 1 :=
      (log_lt_log_iff hpos one_pos).mp (by rw [log_one]; linarith [hb.2, ha.2])
    linarith

/-- One closed segment with the one-sided limits chosen at its endpoints.
The chart-time budget applies only to subintervals inside the band. -/
def Passage (Q δ w L v D b₀ b₁ : ℝ) : Prop :=
  ∃ (T : ℝ) (b r σ : ℝ → ℝ), 0 ≤ T ∧ b 0 = b₀ ∧ b T = b₁ ∧
    ContinuousOn b (Icc 0 T) ∧ ContinuousOn σ (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, 0 < r t ∧ log (r t) - b t ∈ Icc 0 w) ∧
    (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ b t ∧ deriv b t ≤ 0 ∧
      (|(r t) ^ 2 / Q - 1| < δ / 2 →
        DifferentiableAt ℝ σ t ∧ v ≤ deriv σ t ∧ -deriv b t ≤ L)) ∧
    ∀ x y, x ≤ y → Icc x y ⊆ Icc 0 T →
      (∀ t ∈ Icc x y, |(r t) ^ 2 / Q - 1| < δ / 2) → σ y - σ x ≤ D

/-- On a ray-free segment b cannot even reach the midpoint from above.
The key monotone quantity in the band is v b + L σ. -/
theorem Passage.protected {b₀ b₁ : ℝ}
    (h : Passage Q δ w L v D b₀ b₁) (hQ : 0 < Q) (hδ : 0 < δ)
    (hw : 0 < w) (hs : w < δ / 100) (hv : 0 < v) (hL : 0 ≤ L)
    (hcost : L * D < v * (w / 2)) (hstart : floorLevel Q δ + w ≤ b₀) :
    floorLevel Q δ + w / 2 < b₁ := by
  obtain ⟨T,b,r,σ,hT,rfl,rfl,hb,hσ,ha,hd,hD⟩ := h
  have hm : AntitoneOn b (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hb
    · rw [interior_Icc]
      exact fun _ ht => (hd _ ht).1.differentiableWithinAt
    · rw [interior_Icc]
      exact fun _ ht => (hd _ ht).2.1
  by_contra! hend
  have hi := intermediate_value_Icc' hT hb
  obtain ⟨x,hx,hex⟩ := hi (show floorLevel Q δ + w ∈ Icc (b T) (b 0) from
    ⟨by linarith, hstart⟩)
  obtain ⟨y,hy,hey⟩ := hi (show floorLevel Q δ + w / 2 ∈ Icc (b T) (b 0) from
    ⟨hend, by linarith⟩)
  have hxy : x ≤ y := le_of_not_gt fun hlt => by linarith [hm hy hx hlt.le]
  have hi' : Icc x y ⊆ Icc 0 T := Icc_subset_Icc hx.1 hy.2
  have hpass (t) (ht : t ∈ Icc x y) : |(r t) ^ 2 / Q - 1| < δ / 2 := by
    apply in_test (ha t (hi' ht)).1 hQ hδ hs (ha t (hi' ht)).2
    exact ⟨by linarith [hm (hi' ht) hy ht.2], by linarith [hm hx (hi' ht) ht.1]⟩
  have hinc : MonotoneOn (fun t => v * b t + L * σ t) (Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => v * deriv b t + L * deriv σ t)
      (convex_Icc _ _) ((continuousOn_const.mul (hb.mono hi')).add
        (continuousOn_const.mul (hσ.mono hi')))
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := Ioo_subset_Ioo hx.1 hy.2 ht
      have hdσ := ((hd _ ht').2.2 (hpass _ (Ioo_subset_Icc_self ht))).1
      exact (((hd _ ht').1.hasDerivAt.const_mul v).add
        (hdσ.hasDerivAt.const_mul L)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,hv',hL'⟩ :=
        (hd t (Ioo_subset_Ioo hx.1 hy.2 ht)).2.2 (hpass t (Ioo_subset_Icc_self ht))
      linarith [mul_le_mul_of_nonneg_left hL' hv.le, mul_le_mul_of_nonneg_left hv' hL]
  have hm' := hinc (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  dsimp only at hm'
  rw [hex,hey] at hm'
  linarith [mul_le_mul_of_nonneg_left (hD x y hxy hi' hpass) hL]

/-- Each completed segment ends with a jump. The last segment may end
before reaching the ray. The initial inequality follows
from squared radius Q and an angle in [0,2π]. -/
def Trace (Q δ w L v D r : ℝ) : Prop :=
  ∃ b₀ b b₁ : ℝ, log Q / 2 - w ≤ b₀ ∧
    Relation.ReflTransGen (fun x y => Passage Q δ w L v D x (y - w)) b₀ b ∧
    Passage Q δ w L v D b b₁ ∧ 0 < r ∧ b₁ ≤ log r

/-- A uniform lower bound on the radius, for every finite number of
crossings and also for an incomplete final passage. -/
theorem Trace.lower {r : ℝ} (h : Trace Q δ w L v D r)
    (hQ : 0 < Q) (hδ : 0 < δ) (hw : 0 < w) (hs : w < δ / 100)
    (hv : 0 < v) (hL : 0 ≤ L) (hcost : L * D < v * (w / 2)) :
    exp (floorLevel Q δ) < r := by
  obtain ⟨b₀,b,b₁,h₀,hj,hl,hr,hb⟩ := h
  have htop : floorLevel Q δ + w ≤ b := by
    clear hl
    induction hj with
    | refl => unfold floorLevel; linarith
    | tail _ hstep ih =>
      have hmid := Passage.protected hstep hQ hδ hw hs hv hL hcost ih
      linarith
  apply (lt_log_iff_exp_lt hr).mp
  linarith [hl.protected hQ hδ hw hs hv hL hcost htop]

/-- A trajectory satisfying the estimates at every finite time cannot
converge to zero. -/
theorem not_tendsto_zero {r : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → Trace Q δ w L v D (r t))
    (hQ : 0 < Q) (hδ : 0 < δ) (hw : 0 < w) (hs : w < δ / 100)
    (hv : 0 < v) (hL : 0 ≤ L) (hcost : L * D < v * (w / 2)) :
    ¬ Tendsto r atTop (𝓝 0) := by
  intro ht
  obtain ⟨t,ht',hsmall⟩ := ((eventually_ge_atTop 0).and
    (ht.eventually (gt_mem_nhds (exp_pos (floorLevel Q δ))))).exists
  exact (h t ht').lower hQ hδ hw hs hv hL hcost |>.not_ge hsmall.le

/-- The epoch length contributes only p extra powers of Q⁻¹. -/
private theorem length_bound {R Q : ℝ} (hR : 2 < R) (hQ : 0 < Q)
    (T : ℕ) (hq : Q ≤ 1 / R ^ (T + 1)) :
    Q ≤ 1 / R ∧ ((T : ℝ) + 1) * Q ≤ 1 := by
  have hr : 1 < R := by linarith
  have hr' : 0 < R := by linarith
  constructor
  · exact hq.trans (one_div_le_one_div_of_le hr'
      (le_self_pow₀ hr.le (by omega)))
  · have hl : (T : ℝ) + 1 ≤ R ^ (T + 1) := by
      calc
        _ ≤ (2 : ℝ) ^ T := by exact_mod_cast Nat.lt_two_pow_self (n := T)
        _ ≤ R ^ T := pow_le_pow_left₀ (by norm_num) hR.le T
        _ ≤ R ^ (T + 1) := pow_le_pow_right₀ hr.le (by omega)
    exact (mul_le_mul hl hq hQ.le (by positivity)).trans_eq
      (by field_simp)

/-- The damping exponent is chosen once for all inputs and tape lengths.
A bounds the damping coefficient, B bounds the duration in chart time and
c bounds the speed coefficient from below. Here w = 2πλ. -/
theorem uniform_cost {R A B c : ℝ} (hR : 2 < R) (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (hw : 0 < w) (J p : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 8 * J + 1 < k ∧
      ∀ (T : ℕ) (Q : ℝ), 0 < Q → Q ≤ 1 / R ^ (T + 1) →
        A * (2 * Q) ^ (k - 4 * J) * (B * ((T : ℝ) + 1) ^ p) <
          c * Q ^ (8 * J) * (w / 2) := by
  let m := 8 * J + p
  have hr : 0 < R := by linarith
  have ht : Tendsto (fun i : ℕ => A * B * 2 ^ m * (2 / R) ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2 / R by positivity) ((div_lt_one hr).mpr hR)).const_mul (A * B * 2 ^ m)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (show 0 < c * (w / 2) by positivity)))
  refine ⟨4 * J + m + N + 2, fun k hk => ⟨by unfold m at hk; omega, ?_⟩⟩
  intro T Q hQ hq
  obtain ⟨hrq,htq⟩ := length_bound hR hQ T hq
  let i := k - 4 * J - m
  have hi : N ≤ i := by unfold i; omega
  have h1 : (2 * Q) ^ i ≤ (2 / R) ^ i := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hrq (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : (((T : ℝ) + 1) * Q) ^ p ≤ 1 :=
    pow_le_one₀ (by positivity) htq
  calc
    _ = A * B * 2 ^ m * (2 * Q) ^ i * (((T : ℝ) + 1) * Q) ^ p * Q ^ (8 * J) := by
      rw [show k - 4 * J = m + i by unfold i; omega, pow_add, mul_pow (2 : ℝ) Q m,
        show Q ^ m = Q ^ (8 * J) * Q ^ p by unfold m; rw [pow_add], mul_pow (_ + 1) Q]
      ring
    _ ≤ A * B * 2 ^ m * (2 / R) ^ i * 1 * Q ^ (8 * J) := by gcongr
    _ < c * (w / 2) * Q ^ (8 * J) := by
      rw [mul_one]
      exact mul_lt_mul_of_pos_right (hN i hi) (by positivity)
    _ = _ := by ring

/-- One exponent works for every authentic itinerary admitted by the
estimates of Section 7, including all partial terminal passages. -/
theorem uniform_barrier {R A B c : ℝ} (hR : 2 < R) (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (hδ : 0 < δ) (hw : 0 < w) (hs : w < δ / 100) (J p : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 8 * J + 1 < k ∧
      ∀ (T : ℕ) (Q : ℝ), 0 < Q → Q ≤ 1 / R ^ (T + 1) →
        ∀ (r : ℝ → ℝ),
          (∀ t : ℝ, 0 ≤ t → Trace Q δ w (A * (2 * Q) ^ (k - 4 * J))
            (c * Q ^ (8 * J)) (B * ((T : ℝ) + 1) ^ p) (r t)) →
          ¬ Tendsto r atTop (𝓝 0) := by
  obtain ⟨k₀,hk₀⟩ := uniform_cost hR hA hB hc hw J p
  refine ⟨k₀, fun k hk => ⟨(hk₀ k hk).1, fun T Q hQ hq _ h => ?_⟩⟩
  exact not_tendsto_zero h hQ hδ hw hs (by positivity) (by positivity)
    ((hk₀ k hk).2 T Q hQ hq)

variable {J k : ℕ} {Q s δ γ χ β a a₀ u u₀ : ℝ}

/-- The odd perturbing monomial in χ satisfies the required loss
estimate in the unit ball, including the equator. -/
theorem parity_bound {x : ℝ} (hk : 4 * J ≤ k) (hx : x ^ 2 ≤ s) (hs : s ≤ 1) :
    |(1 + x ^ (2 * k + 1 - 8 * J) / 100) - 1| ≤ s ^ (k - 4 * J) / 100 := by
  have hx' : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100), abs_pow]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ |x| ^ (2 * (k - 4 * J)) := pow_le_pow_of_le_one (abs_nonneg _) hx' (by omega)
    _ ≤ _ := by
      rw [pow_mul, sq_abs]
      exact pow_le_pow_left₀ (sq_nonneg _) hx _

/-- In the unit ball the parity perturbation costs at most half the
leading damping term. Here β = λ B₀ and s is the squared radius. -/
theorem loss_bounds (hγ : 0 < γ) (hs : s ∈ Icc 0 1)
    (hχ : |χ - 1| ≤ s ^ (k - 4 * J) / 100) (hβ : |β| ≤ γ / 2) :
    γ * (s ^ (k - 4 * J) + s ^ k) + (χ - 1) * β ∈
      Icc (γ / 2 * s ^ (k - 4 * J)) (3 * γ * s ^ (k - 4 * J)) := by
  have hmono := pow_le_pow_of_le_one hs.1 hs.2 (Nat.sub_le k (4 * J))
  have herr := mul_le_mul hχ hβ (abs_nonneg β) (by have := hs.1; positivity)
  rw [← abs_mul, abs_le] at herr
  have hg := mul_le_mul_of_nonneg_left hmono hγ.le
  have hn := mul_nonneg hγ.le (pow_nonneg hs.1 k)
  constructor <;> linarith [herr.1,herr.2]

/-- Four denominator factors at the two inspections. The factor
(1 + |U|²)^L₀ and w^(ℓ-1) are included in the compact factor u below. -/
noncomputable def denominator (J : ℕ) (a s d y : ℝ) : ℝ :=
  ((a ^ 2 + d ^ 2) * (a ^ 2 + y ^ 2) * (s ^ 2 + d ^ 2) * (s ^ 2 + y ^ 2)) ^ J

/-- Speed coefficient independent of the input, tape length and Q. -/
noncomputable def speed (J : ℕ) (a₀ u₀ : ℝ) : ℝ := 1 / 2 * u₀ * (a₀ ^ 4 * (1 / 2) ^ 4) ^ J

theorem speed_pos (ha₀ : 0 < a₀) (hu₀ : 0 < u₀) : 0 < speed J a₀ u₀ := by
  unfold speed
  positivity

theorem chart_lower {V Ψ : ℝ} (d y : ℝ) (hδ : δ < 1) (hQ : 0 < Q)
    (ha₀ : 0 < a₀) (ha : a₀ * Q ≤ a) (hu₀ : 0 < u₀) (hu : u₀ ≤ u)
    (hχ : 1 / 2 ≤ χ) (hV : 1 ≤ V) (hΨ : 1 ≤ Ψ) (hs : |s / Q - 1| < δ / 2) :
    speed J a₀ u₀ * Q ^ (8 * J) ≤ χ * u * denominator J a s d y * V * Ψ := by
  have hs' : 1 / 2 * Q ≤ s := (le_div_iff₀ hQ).mp (by linarith [(abs_lt.mp hs).1])
  have hda (z : ℝ) : (a₀ * Q) ^ 2 ≤ a ^ 2 + z ^ 2 :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hds (z : ℝ) : (1 / 2 * Q) ^ 2 ≤ s ^ 2 + z ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hs' 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hd : ((a₀ * Q) ^ 2 * (a₀ * Q) ^ 2 * (1 / 2 * Q) ^ 2 * (1 / 2 * Q) ^ 2) ^ J ≤
      denominator J a s d y := by
    unfold denominator
    gcongr <;> first | apply hda | apply hds
  calc
    _ = 1 / 2 * u₀ * ((a₀ * Q) ^ 2 * (a₀ * Q) ^ 2 * (1 / 2 * Q) ^ 2 *
        (1 / 2 * Q) ^ 2) ^ J * 1 * 1 := by
          unfold speed
          rw [pow_mul, mul_assoc, ← mul_pow]
          ring
    _ ≤ _ := by
      have hu' := hu₀.trans_le hu
      have hχ' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hχ
      have hV' := zero_lt_one.trans_le hV
      have hden : 0 ≤ denominator J a s d y := by unfold denominator; positivity
      gcongr

/-- Convert the physical equations on a single ray-free passage into the
hypotheses of the barrier estimate. The function α is λ times the angle,
with the one-sided representatives at the endpoints. -/
theorem Passage.of_chart {T : ℝ} (r α σ : ℝ → ℝ)
    (hT : 0 ≤ T) (hQ : 0 < Q) (hδ : δ < 1) (hγ : 0 < γ)
    (ha₀ : 0 < a₀) (ha : a₀ * Q ≤ a) (hu₀ : 0 < u₀)
    (hr : ContinuousOn (fun t => log (r t)) (Icc 0 T))
    (hα : ContinuousOn α (Icc 0 T)) (hσ : ContinuousOn σ (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, r t ∈ Ioc 0 1 ∧ α t ∈ Icc 0 w)
    (hd : ∀ t ∈ Ioo 0 T, ∃ χ β : ℝ,
      |χ - 1| ≤ (r t ^ 2) ^ (k - 4 * J) / 100 ∧ |β| ≤ γ / 2 ∧
      HasDerivAt (fun s => log (r s))
        (β - γ * ((r t ^ 2) ^ (k - 4 * J) + (r t ^ 2) ^ k)) t ∧
      HasDerivAt α (χ * β) t ∧
      (|r t ^ 2 / Q - 1| < δ / 2 → ∃ u V Ψ d y : ℝ, u₀ ≤ u ∧ 1 ≤ V ∧ 1 ≤ Ψ ∧
        HasDerivAt σ (χ * u * denominator J a (r t ^ 2) d y * V * Ψ) t))
    (hD : ∀ x y, x ≤ y → Icc x y ⊆ Icc 0 T →
      (∀ t ∈ Icc x y, |r t ^ 2 / Q - 1| < δ / 2) → σ y - σ x ≤ D) :
    Passage Q δ w (3 * γ * (2 * Q) ^ (k - 4 * J)) (speed J a₀ u₀ * Q ^ (8 * J)) D
      (log (r 0) - α 0) (log (r T) - α T) := by
  refine ⟨T, fun t => log (r t) - α t, r, σ, hT, rfl, rfl, hr.sub hα, hσ, ?_, ?_, hD⟩
  · intro t ht
    exact ⟨(hb t ht).1.1, by simpa using (hb t ht).2⟩
  intro t ht
  obtain ⟨χ,β,hχ,hβ,hl,hθ,hchart⟩ := hd t ht
  have hrt := (hb t (Ioo_subset_Icc_self ht)).1
  have hs : r t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hrt.1.le hrt.2⟩
  obtain ⟨hlow,hhigh⟩ := loss_bounds hγ hs hχ hβ
  have h' : HasDerivAt (fun t => log (r t) - α t) _ t := hl.sub hθ
  refine ⟨h'.differentiableAt, ?_, fun htest => ?_⟩
  · rw [h'.deriv]
    linarith [mul_nonneg (by positivity : 0 ≤ γ / 2) (pow_nonneg hs.1 (k - 4 * J))]
  obtain ⟨u,V,Ψ,d,y,hu,hV,hΨ,hdσ⟩ := hchart htest
  have hχ' : 1 / 2 ≤ χ := by
    linarith [(abs_le.mp hχ).1,pow_le_one₀ hs.1 hs.2 (n := k - 4 * J)]
  refine ⟨hdσ.differentiableAt, ?_, ?_⟩
  · rw [hdσ.deriv]
    exact chart_lower d y hδ hQ ha₀ ha hu₀ hu hχ' hV hΨ htest
  · have hupper : r t ^ 2 ≤ 2 * Q :=
      (div_le_iff₀ hQ).mp (by linarith [(abs_lt.mp htest).2])
    rw [h'.deriv]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hupper (k - 4 * J))
      (by positivity : 0 ≤ 3 * γ)]

end Stability.Barrier
