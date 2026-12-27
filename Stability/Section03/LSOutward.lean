import Stability.Section03.Inward

/-!
Lower estimate for the signed score in Section 3. A lattice point of
large norm gives an outward test throughout the strip indicated below.
-/
noncomputable section
namespace Stability.Pulses
open Real
variable {ι : Type} [Fintype ι]

theorem norm_sq_le_size (h : ι → ℝ) : ‖h‖ ^ 2 ≤ size h := by
  have hs : 0 ≤ size h := by unfold size; positivity
  apply (Real.sq_le hs).mpr
  constructor
  · exact (neg_nonpos.mpr (sqrt_nonneg _)).trans (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact (Finset.single_le_sum (f := fun i => h i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

variable {T C : ℝ} {D d : ℕ} {y h : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {e : ℕ}

theorem near_penalty (hc : 0 < C) (hl : Scalar.PolyLip f C d)
    (hy : f e y = 0) (hz : ∀ i, ∃ z : ℤ, y i = z)
    (ht : 100 + (e:ℝ) + C + 100 * Fintype.card ι ≤ T)
    (hb : ‖y‖ ≤ T) (he : T^(D+(2*d+1)) * ‖h-y‖ ≤ 1) :
    ‖h-y‖ ≤ 1 ∧ T^D * error (f e) h ≤ 1 + 8 * Fintype.card ι := by
  have ht' : 100 ≤ T := by
    linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hT : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  have hB : T^D * ‖h-y‖ ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (Nat.le_add_right D _)) (norm_nonneg _)) he
  have hδ : ‖h-y‖ ≤ 1 := le_trans
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hT)) hB
  have hbase : 1 + (e:ℝ) + ‖h‖ + ‖y‖ ≤ T ^ 2 := by
    have he' : (e:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    have hdist := norm_le_norm_add_norm_sub y h
    rw [norm_sub_rev] at hdist
    nlinarith
  have hC : C ≤ T := by
    linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hL : C * (1 + (e:ℝ) + ‖h‖ + ‖y‖)^d ≤ T^(2*d+1) := by
    rw [pow_succ, pow_mul, mul_comm C]; gcongr
  have hp : T^D * |f e h| ≤ 1 := by
    have hl' := hl e h y
    rw [hy, sub_zero] at hl'
    calc
      _ ≤ T^D * (T^(2*d+1) * ‖h-y‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hl'.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      _ ≤ 1 := by rw [← mul_assoc,← pow_add]; exact he
  have hs : T^D * (f e h)^2 ≤ 1 := by
    have hu : |f e h| ≤ 1 := le_trans
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hT)) hp
    rw [← sq_abs, sq, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hu).trans hp
  have hi (i : ι) : T^D * (1 - cos (2*π*h i)) ≤ 8 := by
    have hcos : cos (2*π*y i) = 1 := by
      obtain ⟨z, hz'⟩ := hz i
      rw [hz', mul_comm, Real.cos_int_mul_two_pi]
    have hd := Real.abs_cos_sub_cos_le (2*π*y i) (2*π*h i)
    rw [hcos, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos, abs_sub_comm (y i)] at hd
    have hd' : |h i - y i| ≤ ‖h-y‖ := norm_le_pi_norm (h-y) i
    calc
      _ ≤ T^D * (2*π*‖h-y‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left hd' two_pi_pos.le))
      _ = 2*π*(T^D * ‖h-y‖) := by ring
      _ ≤ 8 := by linarith [mul_le_of_le_one_right two_pi_pos.le hB,pi_le_four]
  refine ⟨hδ, ?_⟩
  unfold error
  rw [mul_add, Finset.mul_sum]
  refine add_le_add hs ?_
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

def cap (j : ℝ) := 1 / (4 * (1 + j^2))

theorem cap_bounds (j : ℝ) : cap j ∈ Set.Ioc (0:ℝ) 1 := by
  unfold cap
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg j])⟩

theorem near_score (hc : 0 < C) (hl : Scalar.PolyLip f C d)
    (hy : f e y = 0) (hz : ∀ i, ∃ z : ℤ, y i = z)
    (ht : 100 + (e:ℝ) + C + 100 * Fintype.card ι ≤ T)
    (hb : ‖y‖ ≤ T) (hb' : T ≤ 2*‖y‖) (he : T^(D+(2*d+1)) * ‖h-y‖ ≤ 1)
    (a : ι) {x : ℝ} (hx : x ∈ Set.Icc 0 (cap (y a))) : 1 ≤ score a (f e) D T x h := by
  obtain ⟨hd, hpen⟩ := near_penalty hc hl hy hz ht hb he
  have ht' : 100 ≤ T := by
    linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hn : 8 * (Fintype.card ι : ℝ) ≤ T := by
    linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hha : |h a| ≤ |y a| + 1 := by
    have hi : |h a - y a| ≤ ‖h-y‖ := norm_le_pi_norm (h-y) a
    linarith [abs_sub_abs_le_abs_sub (h a) (y a)]
  have hw : 1/4 ≤ 1 - (1 + h a ^ 2)*x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hha 2
    rw [sq_abs] at hh
    have hq : 1 + h a ^ 2 ≤ 3 * (1 + y a ^ 2) := by
      nlinarith [sq_abs (y a),sq_nonneg (|y a|-1)]
    have hu := (le_div_iff₀ (by positivity : 0 < 4 * (1+y a ^ 2))).mp hx.2
    linarith [mul_le_mul_of_nonneg_right hq hx.1]
  have hs : T ≤ size h := by
    have h₁ : T ≤ 2*(‖h‖ + 1) := by linarith [norm_le_norm_add_norm_sub h y]
    nlinarith [norm_sq_le_size h]
  have hs' : 100 * T^2 ≤ size h ^ 4 := by
    have hs₀ : 0 ≤ T := by linarith
    have hl' : 100 ≤ T^2 := by nlinarith
    calc
      _ ≤ T^2 * T^2 := mul_le_mul_of_nonneg_right hl' (sq_nonneg _)
      _ = T^4 := by ring
      _ ≤ _ := by gcongr
  unfold score
  nlinarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ size h ^ 4 by positivity)]

end Stability.Pulses
