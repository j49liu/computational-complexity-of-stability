import Mathlib

/-! Appendix C, Lemma C.4. We bound the error in the count of large
turns independently of the initial phase and the homogeneous coefficient.
The estimate applies to periodic rotations as well as irrational ones. -/
noncomputable section
namespace Stability.Turns
open Complex Filter Finset Set
open scoped ComplexConjugate

/-- The homogeneous coefficient is at least half the fixed separation. -/
def large (D κ z : ℂ) (j : ℕ) := ‖D‖/2 ≤ ‖D + κ * z^j‖

instance (D κ z : ℂ) : DecidablePred (large D κ z) := fun j =>
  inferInstanceAs (Decidable (‖D‖/2 ≤ ‖D + κ * z^j‖))

def count (D κ z : ℂ) (N : ℕ) := ((range N).filter (large D κ z)).card

private theorem small_projection (D w : ℂ) (h : ‖D + w‖ < ‖D‖/2) :
    ‖D‖ * ‖w‖ + 2 * (conj D * w).re ≤ 0 := by
  have hsq : ‖D + w‖^2 = ‖D‖^2 + ‖w‖^2 + 2 * (conj D * w).re := by
    simp only [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,mul_re,conj_re,conj_im]
    ring
  nlinarith [sq_nonneg (‖w‖ - ‖D‖ / 2),sq_nonneg ‖D‖,
    pow_le_pow_left₀ (norm_nonneg _) h.le 2]

private theorem turn_projection (D κ : ℂ) {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖D‖ * ‖κ‖ + 2 * (conj D * κ * z^j).re ≤
      3 * (‖D‖ * ‖κ‖) * (if large D κ z j then (1:ℝ) else 0) := by
  split
  · have h := re_le_norm (conj D * κ * z^j)
    simp only [norm_mul,norm_conj,norm_pow,hz,one_pow,mul_one] at h
    linarith
  · next h =>
      have hp := small_projection D (κ*z^j) (lt_of_not_ge h)
      simpa only [norm_mul,norm_pow,hz,one_pow,mul_one,mul_zero,mul_assoc] using hp

private theorem projection_sum (D κ : ℂ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (N : ℕ) :
    -(‖D‖ * ‖κ‖ * (2 / ‖z-1‖)) ≤ ∑ j ∈ range N, (conj D * κ * z^j).re := by
  rw [← re_sum,← Finset.mul_sum,geom_sum_eq hne]
  apply le_trans _ (abs_le.mp (abs_re_le_norm _)).1
  rw [neg_le_neg_iff,norm_mul,norm_mul,norm_conj,norm_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [norm_pow,hz,one_add_one_eq_two] using (norm_sub_le (z^N) 1)

/-- The discrepancy is uniform in both coefficients and the starting
turn. A shift of j by m is absorbed into κ by multiplication by z^m. -/
theorem count_bound (D κ : ℂ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (N : ℕ) :
    (N:ℝ) ≤ 3 * count D κ z N + 4 / ‖z-1‖ := by
  have all_large (h : ∀ j, large D κ z j) : count D κ z N = N := by
    simp [count,h]
  have hc : 0 ≤ 4 / ‖z-1‖ := by positivity
  by_cases hd : D = 0
  · rw [all_large (by intro j; simp [large,hd]; positivity)]
    linarith
  by_cases hk : κ = 0
  · rw [all_large (by intro j; simp [large,hk])]
    linarith
  have hs := Finset.sum_le_sum (s := range N) (fun j _ => turn_projection D κ hz j)
  rw [Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_boole] at hs
  have hl := projection_sum D κ hz hne N
  have hpos : 0 < ‖D‖ * ‖κ‖ := mul_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hk)
  apply le_of_mul_le_mul_left _ hpos
  unfold count
  simp only [div_eq_mul_inv] at hl ⊢
  linarith



theorem frequency {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D κ : ℂ, 1/3 - ε ≤ (count D κ z N:ℝ) / N := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((4 / ‖z-1‖)/(3*ε))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with N hN hN'
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN')
  have he := (div_lt_iff₀ (by positivity : 0 < 3*ε)).mp
    (hM.trans_le (show (M:ℝ) ≤ N by exact_mod_cast hN))
  intro D κ
  apply (le_div_iff₀ hpos).mpr
  linarith [count_bound D κ hz hne N]

def rotation (p : ℝ) := Complex.exp ((↑(2 * Real.pi * p) : ℂ) * I)

theorem rotation_unit (p : ℝ) : ‖rotation p‖ = 1 := norm_exp_ofReal_mul_I _

theorem rotation_ne {p : ℝ} (hp : ∀ n : ℤ, p ≠ n) : rotation p ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) I_ne_zero
  apply hp n
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast]
  apply mul_right_cancel₀ hne
  rw [← hn]
  push_cast
  ring

theorem rotation_pow (p : ℝ) (j : ℕ) :
    rotation p ^ j = Complex.exp ((↑(2 * Real.pi * p * j) : ℂ) * I) := by
  rw [rotation,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem noninteger_frequency {p : ℝ} (hp : ∀ n : ℤ, p ≠ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D κ : ℂ, 1/3 - ε ≤ (count D κ (rotation p) N:ℝ) / N :=
  frequency (rotation_unit p) (rotation_ne hp) hε


/-- The radial equation in auxiliary time, with u = T²/D. -/
def radial (q C s u : ℝ) := 2 * (-(q^8) - s^2 + C * q^4 * u * s) * s

def rate (q C s u : ℝ) := 2 * (q^8 / s + s - C * q^4 * u)

theorem reciprocal {q C t : ℝ} {s u : ℝ → ℝ} (hs : 0 < s t)
    (hd : HasDerivAt s (radial q C (s t) (u t)) t) :
    HasDerivAt (fun v => (s v)⁻¹) (rate q C (s t) (u t)) t := by
  convert hd.inv hs.ne' using 1
  unfold rate radial
  field_simp
  ring

theorem rate_bound {q C s u : ℝ} (hs : 0 < s) :
    2 * q^4 * (2 - C * u) ≤ rate q C s u := by
  have h : 2 * q^4 ≤ q^8 / s + s := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hs]
    nlinarith [sq_nonneg (q^4-s)]
  unfold rate
  linarith

private theorem increment {f v : ℝ → ℝ} {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (v t) t)
    (hL : ∀ t ∈ Set.Ioo a b, L ≤ v t) :
    L * (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with he|hlt
  · simp [he]
  have hc : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hd t (ha.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f v hlt hc
    (fun t ht => hd t (ha.trans ht.1.le))
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (he ▸ hL t ht)

/-- Compare the full turn with its middle sector. A turn has length
at most 2L in auxiliary time, while a large turn contains an interval
of length at least L/3 on which the stronger rate holds. -/
theorem turn_increment {f v : ℝ → ℝ} {a b L Q : ℝ} (hQ : 0 < Q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hlen : b - a ≤ 2 * L)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (v t) t)
    (hw : ∀ t, 0 ≤ t → -(Q/100) ≤ v t)
    {P : Prop} [Decidable P]
    (hsec : P → ∃ c d, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ L / 3 ≤ d-c ∧
      ∀ t ∈ Set.Ioo c d, Q ≤ v t) :
    Q*L/3 * (if P then (1:ℝ) else 0) - Q*L/50 ≤ f b - f a := by
  have weak {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :=
    increment hx hxy hd (fun t ht => hw t (hx.trans ht.1.le))
  have h₁ := mul_le_mul_of_nonneg_left hlen hQ.le
  split
  · next hp =>
    obtain ⟨c,d,hac,hcd,hdb,hL,hv⟩ := hsec hp
    have h₂ := mul_le_mul_of_nonneg_left hL hQ.le
    have h₃ := mul_le_mul_of_nonneg_left hcd hQ.le
    linarith [weak ha hac,increment (ha.trans hac) hcd hd hv,
      weak ((ha.trans hac).trans hcd) hdb]
  · linarith [weak ha hab]

theorem growth {D κ z : ℂ} {f : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (h : ∀ j : ℕ, A/3 * (if large D κ z j then (1:ℝ) else 0) - A/50 ≤
      f (j+1) - f j) (N : ℕ) :
    A * ((N:ℝ)/12 - (4/‖z-1‖)/9) ≤ f N - f 0 := by
  have hs := sum_le_sum (s := range N) (fun j _ => h j)
  rw [sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,card_range,
    nsmul_eq_mul,sum_range_sub] at hs
  have hc := mul_le_mul_of_nonneg_left (count_bound D κ hz hne N) hA.le
  unfold count at hc
  linarith [mul_nonneg hA.le (Nat.cast_nonneg (α := ℝ) N)]


/-- The reciprocal radial estimate rules out any fixed positive lower
bound on s. Here t j marks a turn boundary, L is 2π in the application,
and the initial incomplete turn can be absorbed into the choice of t 0. -/
theorem radial_contradiction {D κ z : ℂ} {s u : ℝ → ℝ} {t : ℕ → ℝ}
    {q C L δ : ℝ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (hq : 0 < q) (hc : C ∈ Set.Icc (0:ℝ) (2+1/1000)) (hL : 0 < L)
    (hδ : 0 < δ) (hs : ∀ r, 0 ≤ r → δ ≤ s r)
    (hu : ∀ r, 0 ≤ r → u r ≤ 1)
    (hd : ∀ r, 0 ≤ r → HasDerivAt s (radial q C (s r) (u r)) r)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ t (j+1) ∧ t (j+1) - t j ≤ 2 * L)
    (hsec : ∀ j, large D κ z j → ∃ c d, t j ≤ c ∧ c ≤ d ∧ d ≤ t (j+1) ∧
      L / 3 ≤ d-c ∧ ∀ r ∈ Set.Ioo c d, u r ≤ 1/4) : False := by
  have hpos : 0 < q^4 := by positivity
  have hr (r : ℝ) (hr : 0 ≤ r) := reciprocal (hδ.trans_le (hs r hr)) (hd r hr)
  have hw (r : ℝ) (hr : 0 ≤ r) : -(q^4/100) ≤ rate q C (s r) (u r) := by
    apply le_trans _ (rate_bound (hδ.trans_le (hs r hr)))
    have h : C * u r ≤ 2+1/1000 :=
      (mul_le_of_le_one_right hc.1 (hu r hr)).trans hc.2
    linarith [mul_le_mul_of_nonneg_left h hpos.le]
  have hi (j : ℕ) :
      q^4*L/3 * (if large D κ z j then (1:ℝ) else 0) - q^4*L/50 ≤
        (s (t (j+1)))⁻¹ - (s (t j))⁻¹ := by
    refine turn_increment hpos (ht j).1 (ht j).2.1 (ht j).2.2 hr hw ?_
    intro hj
    obtain ⟨c,d,hc',hcd,hd',hlen,hsec'⟩ := hsec j hj
    refine ⟨c,d,hc',hcd,hd',hlen,fun r hr' => ?_⟩
    have hn := ((ht j).1.trans hc').trans hr'.1.le
    apply le_trans _ (rate_bound (hδ.trans_le (hs r hn)))
    have h := (mul_le_mul_of_nonneg_left (hsec' r hr') hc.1).trans
      (mul_le_mul_of_nonneg_right hc.2 (by norm_num : (0:ℝ) ≤ 1/4))
    linarith [mul_le_mul_of_nonneg_left h hpos.le]
  have hA := mul_pos hpos hL
  obtain ⟨N,hN⟩ := exists_nat_gt (12 * (δ⁻¹/(q^4*L) + (4/‖z-1‖)/9))
  have hbig : δ⁻¹ < ((N:ℝ)/12 - (4/‖z-1‖)/9) * (q^4*L) :=
    (div_lt_iff₀ hA).mp (by linarith)
  have hlo := growth (f := fun j => (s (t j))⁻¹) hA hz hne hi N
  have hup := one_div_le_one_div_of_le hδ (hs (t N) (ht N).1)
  rw [one_div,one_div] at hup
  have hzero := inv_pos.mpr (hδ.trans_le (hs (t 0) (ht 0).1))
  linarith



/-- An increasing angle realizes all nonnegative levels. Starting below
zero allows an initial incomplete turn. -/
private theorem levels {θ ω : ℝ → ℝ}
    (h0 : θ 0 ≤ 0) (hθ : ∀ t, 0 ≤ t → HasDerivAt θ (ω t) t)
    (hω : ∀ t, 0 ≤ t → ω t ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ τ : ℝ → ℝ, (∀ a, 0 ≤ a → 0 ≤ τ a ∧ θ (τ a) = a) ∧
      (∀ a b, 0 ≤ a → a ≤ b → τ a ≤ τ b ∧ b - a ≤ τ b - τ a ∧
        τ b - τ a ≤ 2 * (b-a)) ∧ StrictMonoOn θ (Set.Ici 0) := by
  have hlow (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :=
    increment hx hxy hθ (fun r hr => (hω r (hx.trans hr.1.le)).1)
  have hhigh (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :=
    increment hx hxy (v := fun t => -ω t) (f := fun t => -θ t)
      (fun t ht => (hθ t ht).neg)
      (fun r hr => neg_le_neg (hω r (hx.trans hr.1.le)).2)
  have hmono : StrictMonoOn θ (Set.Ici 0) := by
    intro x hx y _ hlt
    linarith [hlow x y hx hlt.le]
  have hex (a : ℝ) : ∃ t, 0 ≤ a → 0 ≤ t ∧ θ t = a := by
    by_cases ha : 0 ≤ a
    · let b := 2 * (a - θ 0)
      have hb : 0 ≤ b := by unfold b; linarith
      have hc : ContinuousOn θ (Set.Icc 0 b) :=
        fun t ht => (hθ t ht.1).continuousAt.continuousWithinAt
      have hab : a ≤ θ b := by linarith [hlow 0 b le_rfl hb,show b = 2*(a-θ 0) from rfl]
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb hc (show a ∈ Set.Icc (θ 0) (θ b)
        from ⟨h0.trans ha,hab⟩)
      exact ⟨t,fun _ => ⟨ht.1,he⟩⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose τ hτ using hex
  refine ⟨τ,hτ,?_,hmono⟩
  intro a b ha hab
  obtain ⟨ha₀,ha'⟩ := hτ a ha
  obtain ⟨hb₀,hb'⟩ := hτ b (ha.trans hab)
  have ht := (hmono.le_iff_le ha₀ hb₀).mp (show θ (τ a) ≤ θ (τ b) by rwa [ha',hb'])
  exact ⟨ht,by linarith [hhigh _ _ ha₀ ht],by linarith [hlow _ _ ha₀ ht]⟩

/-- For the noninteger case the angular differential inequalities
supply the required amount of time in each middle sector. -/
theorem sector_contradiction {D κ : ℂ} {p q C L δ : ℝ} {s u θ ω : ℝ → ℝ}
    (hp : ∀ n : ℤ, p ≠ n) (hq : 0 < q) (hc : C ∈ Set.Icc (0:ℝ) (2+1/1000))
    (hL : 0 < L) (hδ : 0 < δ) (hs : ∀ r, 0 ≤ r → δ ≤ s r)
    (hu : ∀ r, 0 ≤ r → u r ≤ 1)
    (hd : ∀ r, 0 ≤ r → HasDerivAt s (radial q C (s r) (u r)) r)
    (h0 : θ 0 ≤ 0) (hθ : ∀ t, 0 ≤ t → HasDerivAt θ (ω t) t)
    (hω : ∀ t, 0 ≤ t → ω t ∈ Set.Icc (1/2:ℝ) 1)
    (hsec : ∀ j, large D κ (rotation p) j → ∀ r, 0 ≤ r →
      θ r - L*j ∈ Set.Icc (L/3) (2*L/3) → u r ≤ 1/4) : False := by
  obtain ⟨τ,hτ,hbound,hmono⟩ := levels h0 hθ hω
  refine radial_contradiction (D := D) (κ := κ) (t := fun j => τ (L*j))
    (rotation_unit p) (rotation_ne hp) hq hc hL hδ hs hu hd ?_ ?_
  · intro j
    have h := hbound (L*j) (L*(↑(j+1:ℕ))) (by positivity)
      (by push_cast; linarith)
    refine ⟨(hτ _ (by positivity)).1,h.1,?_⟩
    push_cast at *
    linarith [h.2.2]
  intro j hj
  let c := L*j + L/3
  let d := L*j + 2*L/3
  have h₁ := hbound (L*j) c (by positivity) (by unfold c; linarith)
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have h₂ := hbound c d hc₀ (by unfold c d; linarith)
  have h₃ := hbound d (L*↑(j+1:ℕ)) hd₀ (by unfold d; push_cast; linarith)
  refine ⟨τ c,τ d,h₁.1,h₂.1,h₃.1,?_,?_⟩
  · have he : d - c = L/3 := by unfold d c; ring
    exact he ▸ h₂.2.1
  intro r hr
  obtain ⟨hx,hxc⟩ := hτ c hc₀
  obtain ⟨hy,hyd⟩ := hτ d hd₀
  have hr₀ := hx.trans hr.1.le
  have hlo := hmono.monotoneOn hx hr₀ hr.1.le
  have hhi := hmono.monotoneOn hr₀ hy hr.2.le
  rw [hxc] at hlo
  rw [hyd] at hhi
  unfold c at hlo
  unfold d at hhi
  exact hsec j hj r hr₀ ⟨by linarith,by linarith⟩


private theorem log_estimate {q r : ℝ} (hq : 0 < q) (hq' : q < 1/1000)
    (hr : q^4/5 ≤ r) : -(1/20) ≤ q * Real.log r := by
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₅ : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have h₁ : Real.log 1024 ≤ 10 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
    norm_num
    linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(1024*q))
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one,
    Real.log_mul (by norm_num) hq.ne'] at h
  have hlow := mul_le_mul_of_nonneg_left h hq.le
  have he : q * (1 / (1024 * q) - 1) = 1/1024 - q := by field_simp
  rw [he] at hlow
  have hlog := Real.log_le_log (by positivity : 0 < q^4/5) hr
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hlog
  norm_num at hlog
  linarith [mul_le_mul_of_nonneg_left h₁ hq.le,
    mul_le_mul_of_nonneg_left h₅ hq.le,mul_le_mul_of_nonneg_left hlog hq.le]

/-- Lower bound for the homogeneous factor in the middle sector. Here
a is the real part of -c/ζ, and the annulus gives a ≥ 1/(10q²). -/
theorem sector_growth {q r p a : ℝ} (hq : 0 < q) (hq' : q < 1/1000)
    (hr : q^4/5 ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1/q) (ha : 1/(10*q^2) ≤ a) :
    Real.exp (1/(20*q^2)) ≤ r^p * Real.exp a := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hl := log_estimate hq hq' hr
  have hl' : -(1/(20*q^2)) ≤ Real.log r * p := by
    have h₁ := mul_le_mul_of_nonneg_right hl hp
    have h₂ := (le_div_iff₀ hq).mp hp'
    rw [← neg_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ hq.le]
  rw [Real.rpow_def_of_pos hr',← Real.exp_add,Real.exp_le_exp]
  have he : 1/(10*q^2) = 2*(1/(20*q^2)) := by field_simp; ring
  linarith

theorem sector_ratio {D κ z W₀ H : ℂ} {q b : ℝ} {j : ℕ}
    (hq : 0 < q) (hq' : q < 1/1000) (hb : b ≤ 1)
    (hD : 1/4 ≤ ‖D‖) (hj : large D κ z j)
    (hW : ‖W₀‖ ≤ 10*q) (hH : Real.exp (1/(20*q^2)) ≤ ‖H‖) :
    b / (1 + ‖W₀ + (D + κ*z^j)*H‖^2) ≤ 1/4 := by
  have hq₂ : q^2 < (1/1000:ℝ)^2 := by nlinarith
  have h₁ : 32 ≤ 1/(20*q^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h₂ : 32 ≤ ‖H‖ := by linarith [Real.add_one_le_exp (1/(20*q^2))]
  have h₃ : 1/8 ≤ ‖D + κ*z^j‖ := by unfold large at hj; linarith
  have hm := mul_le_mul h₃ h₂ (by norm_num) (norm_nonneg _)
  have hbnd := norm_sub_le (W₀ + (D + κ*z^j)*H) W₀
  rw [add_sub_cancel_left,norm_mul] at hbnd
  have hbig : 2 ≤ ‖W₀ + (D + κ*z^j)*H‖ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith


open Real in
theorem sector_exponent {φ r q : ℝ}
    (hφ : φ ∈ Set.Icc (2*π/3) (2*(2*π)/3))
    (hq : 0 < q) (hq' : q < 1/1000) (hr : 0 < r) (hr' : r ≤ 4*q^4) :
    1/(10*q^2) ≤ (q*(1-q))^2 * (-Real.cos φ) / r := by
  have hangle : |π-φ| ≤ π/3 := abs_le.mpr ⟨by linarith [hφ.2],by linarith [hφ.1]⟩
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hangle
  rw [Real.cos_pi_div_three,Real.cos_abs,Real.cos_pi_sub] at hcos
  have hsq : (4/5:ℝ) ≤ (1-q)^2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) hr]
  have hmul := mul_le_mul hsq hcos (by norm_num) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ q^4)]

open Real in
/-- The turn representation of the affine solution rules out an orbit
remaining in the annulus. All differential equations here use auxiliary
time. The turn representation itself is a hypothesis. -/
theorem noninteger_exclusion {D κ : ℂ} {p q C δ : ℝ} {s u θ ω : ℝ → ℝ}
    (hp : ∀ n : ℤ, p ≠ n) (hp₀ : 0 ≤ p) (hp' : p ≤ 1/q)
    (hq : 0 < q) (hq' : q < 1/1000) (hc : C ∈ Set.Icc (0:ℝ) (2+1/1000))
    (hδ : 0 < δ) (hs : ∀ t, 0 ≤ t → δ ≤ s t) (hu : ∀ t, 0 ≤ t → u t ≤ 1)
    (hd : ∀ t, 0 ≤ t → HasDerivAt s (radial q C (s t) (u t)) t)
    (h0 : θ 0 ≤ 0) (hθ : ∀ t, 0 ≤ t → HasDerivAt θ (ω t) t)
    (hω : ∀ t, 0 ≤ t → ω t ∈ Set.Icc (1/2:ℝ) 1)
    (hD : 1/4 ≤ ‖D‖)
    (hturn : ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
      θ t - 2*π*j ∈ Set.Ioo (0:ℝ) (2*π) →
      ∃ (r : ℝ) (W₀ H : ℂ), q^4/5 ≤ r ∧ r ≤ 4*q^4 ∧ ‖W₀‖ ≤ 10*q ∧
        ‖H‖ = r^p * Real.exp ((q*(1-q))^2 * (-Real.cos (θ t - 2*π*j)) / r) ∧
        u t = (1-q) / (1 + ‖W₀ + (D + κ * rotation p ^ j) * H‖ ^ 2)) : False := by
  refine sector_contradiction (D := D) (κ := κ) (L := 2*π)
    hp hq hc (by positivity) hδ hs hu hd h0 hθ hω ?_
  intro j hj t ht hφ
  obtain ⟨r,W₀,H,hr,hr',hw,hH,hu'⟩ := hturn j t ht
    ⟨by linarith [hφ.1,pi_pos],by linarith [hφ.2,pi_pos]⟩
  rw [hu']
  refine sector_ratio hq hq' (by linarith) hD hj hw ?_
  rw [hH]
  exact sector_growth hq hq' hr hp₀ hp' (sector_exponent hφ hq hq'
    (lt_of_lt_of_le (by positivity) hr) hr')

end Stability.Turns

