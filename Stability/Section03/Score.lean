import Stability.Section03.Rows

/-! Detecting a lattice witness from the signed pulse score. -/
noncomputable section
namespace Stability.Pulses
open Real
variable {ι : Type} [Fintype ι]

theorem cosine_gap (x : ℝ) : 8 * (x - round x) ^ 2 ≤ 1 - cos (2 * π * x) := by
  have h : |π * x - round x * π| ≤ π/2 := by
    rw [mul_comm (round x : ℝ),← mul_sub,abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le]
  have hs := mul_abs_le_abs_sin h
  rw [sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul] at hs
  rw [mul_comm (round x : ℝ),← mul_sub,abs_mul,abs_of_pos pi_pos,
    ← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hs
  have hb := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq_abs,sq_abs] at hb
  rw [mul_assoc,cos_two_mul_eq_one_sub]
  linarith

def size (h : ι → ℝ) := 1 + ∑ i, h i ^ 2

def error (p : (ι → ℝ) → ℝ) (h : ι → ℝ) :=
  p h ^ 2 + ∑ i, (1 - cos (2 * π * h i))

def score (a : ι) (p : (ι → ℝ) → ℝ) (D : ℕ) (T x : ℝ) (h : ι → ℝ) :=
  (1 - (1 + (h a) ^ 2) * x) * size h ^ 4 - T ^ 2 - T ^ D * error p h

def nearest (h : ι → ℝ) (i : ι) : ℝ := round (h i)

theorem round_bound (p : (ι → ℝ) → ℝ) (h : ι → ℝ) :
    |p h| ≤ √(error p h) ∧ ‖h - nearest h‖ ≤ √(error p h) := by
  have hn (i : ι) : 0 ≤ 1 - cos (2 * π * h i) := sub_nonneg.mpr (cos_le_one _)
  constructor
  · rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn i))
  rw [pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  have hi := Finset.single_le_sum (f := fun j => 1 - cos (2 * π * h j))
    (fun j _ => hn j) (Finset.mem_univ i)
  unfold error nearest
  linarith [cosine_gap (h i),sq_nonneg (p h),sq_nonneg (h i - round (h i))]

variable {p : (ι → ℝ) → ℝ} {h : ι → ℝ} {a : ι} {T x L : ℝ} {D : ℕ}

/-- At a score above −1 the rounded tuple is an exact root, provided
the penalty weight dominates the local growth of p and the size term. -/
theorem detect (hT : 1 < T) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hl : |p (nearest h) - p h| ≤ L * ‖h - nearest h‖)
    (hi : |p (nearest h)| < 1 → p (nearest h) = 0)
    (hw : (L + 1)^2 * size h ^ 4 ≤ T ^ D)
    (hg : -1 < score a p D T x h) :
    (1 + (h a)^2) * x < 1 ∧ T^2 - 1 < size h ^ 4 ∧ p (nearest h) = 0 := by
  have ht : 0 < T := by linarith
  have he : 0 ≤ error p h := add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _))
  have hpen := mul_nonneg (pow_nonneg ht.le D) he
  have hx' : 0 ≤ (1 + (h a)^2) * x := by positivity
  unfold score at hg
  have hbig : 0 < (1 - (1 + h a ^ 2) * x) * size h ^ 4 := by nlinarith
  have hs : (1 - (1 + h a ^ 2) * x) * size h ^ 4 ≤ size h ^ 4 :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  refine ⟨sub_pos.mp (pos_of_mul_pos_left hbig (by positivity)),by linarith,hi ?_⟩
  obtain ⟨h₁,h₂⟩ := round_bound p h
  have hb : |p (nearest h)| ≤ (L + 1) * √(error p h) := by
    linarith [abs_sub_abs_le_abs_sub (p (nearest h)) (p h),mul_le_mul_of_nonneg_left h₂ hL]
  apply hb.trans_lt
  have hp : T ^ D * error p h < size h ^ 4 := by nlinarith
  have hsq : ((L + 1) * √(error p h)) ^ 2 < 1 := by
    rw [mul_pow,sq_sqrt he]
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ size h ^ 4)
    linarith [mul_le_mul_of_nonneg_right hw he]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hsq)


theorem size_bound {b : ℝ} (hb : ‖h‖ ≤ b) :
    size h ≤ 1 + Fintype.card ι * b^2 := by
  have hl : ∀ i, h i ^ 2 ≤ b ^ 2 := by
    intro i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm _ i).trans hb) _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  simpa [size] using add_le_add_right hsum (1:ℝ)

theorem nearest_dist (h : ι → ℝ) : ‖h - nearest h‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => abs_sub_round _

/-- A sufficient penalty exponent. It is uniform in e even though the
threshold for T can depend on e. -/
theorem large_weight {f : ℕ → (ι → ℝ) → ℝ} {C : ℝ} {d : ℕ}
    (hc : 0 < C) (hl : Scalar.PolyLip f C d) (e : ℕ)
    (ht : 100 + (e:ℝ) + C + 100 * Fintype.card ι ≤ T) (hh : ‖h‖ ≤ 10 * T) :
    ∃ L : ℝ, 0 ≤ L ∧ |f e (nearest h) - f e h| ≤ L * ‖h - nearest h‖ ∧
      (L+1)^2 * size h ^ 4 ≤ T ^ (4*d+14) := by
  have he := Nat.cast_nonneg (α := ℝ) e
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
  have hT : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  let L := C * (1 + e + ‖nearest h‖ + ‖h‖) ^ d
  refine ⟨L,by unfold L; positivity,?_,?_⟩
  · rw [norm_sub_rev]
    exact hl _ _ _
  have hs : size h ≤ T ^ 3 := by
    refine (size_bound hh).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (show 1+100*(Fintype.card ι:ℝ) ≤ T by linarith)
      (sq_nonneg T)]
  have hb : 1 + (e:ℝ) + ‖nearest h‖ + ‖h‖ ≤ T ^ 2 := by
    have hdist := norm_le_norm_add_norm_sub h (nearest h)
    nlinarith [nearest_dist h,show 100 ≤ T by linarith]
  have hL : L + 1 ≤ T ^ (2*d+1) := by
    rw [pow_succ,pow_mul]
    have h1 := pow_le_pow_left₀ (by positivity) hb d
    have h2 := one_le_pow₀ (one_le_pow₀ hT (n := 2)) (n := d)
    unfold L
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le,
      mul_le_mul_of_nonneg_right (show C+1 ≤ T by linarith) (by linarith : 0 ≤ (T^2)^d)]
  calc
    _ ≤ (T ^ (2*d+1)) ^ 2 * (T ^ 3)^4 := by unfold L size at *; gcongr
    _ = T ^ (4*d+14) := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; omega


open Filter

/-- Finitely many roots in each bounded range of labels suffice for
the uniform inward sign, with no effective bound on the last root. -/
theorem finite_score {f : ℕ → (ι → ℝ) → ℝ} {C : ℝ} {d : ℕ}
    (hc : 0 < C) (hl : Scalar.PolyLip f C d) (e : ℕ)
    (hi : ∀ h, |f e (nearest h)| < 1 → f e (nearest h) = 0)
    (hf : ∀ B : ℝ, ∃ A : ℝ, ∀ h, |nearest h a| ≤ B → f e (nearest h) = 0 → ‖nearest h‖ ≤ A)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ h, ‖h‖ ≤ 10*T → ∀ x, η ≤ x →
      score a (f e) (4*d+14) T x h ≤ -1 := by
  obtain ⟨A,hA⟩ := hf (1/η+1)
  let B := 1 + (Fintype.card ι:ℝ) * (A+1)^2
  filter_upwards [eventually_ge_atTop (100 + (e:ℝ) + C + 100 * Fintype.card ι),
    eventually_ge_atTop (B^4+2)] with T ht ht'
  intro h hh x hx
  by_contra! hg
  obtain ⟨L,hL,hl',hw⟩ := large_weight hc hl e ht hh
  have hT : 1 < T := by linarith [show 0 ≤ B^4 by positivity]
  obtain ⟨hj,hs,hz⟩ := detect hT (hη.le.trans hx) hL hl' (hi h) hw hg
  have hj' : 1 + h a ^ 2 < 1/η := (lt_div_iff₀ hη).mpr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity)) hj)
  have ha : |nearest h a| ≤ 1/η+1 := by
    have hh' : |h a| ≤ 1 + h a ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (h a + 1),sq_nonneg (h a - 1)]
    have hd : |nearest h a - h a| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round _
    linarith [abs_sub_abs_le_abs_sub (nearest h a) (h a)]
  have hu : ‖h‖ ≤ A+1 := by
    have hdist := norm_le_norm_add_norm_sub (nearest h) h
    rw [norm_sub_rev] at hdist
    linarith [hdist,nearest_dist h,hA h ha hz]
  have hb : size h ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (by unfold size; positivity) (size_bound hu) _
  nlinarith

end Stability.Pulses
