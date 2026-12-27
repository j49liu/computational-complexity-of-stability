import Stability.Section03.LSCurve
import Stability.Section03.LSOutward

/-! Section 3, signs of the radial change. The pulse frequencies are
chosen once for the entire family. An infinite row supplies unbounded
lattice points, each with a good interval of phases. -/
noncomputable section
namespace Stability.Rows
open Real Pulses Filter Set MvPolynomial Rates.Universal
variable {m : ℕ}

theorem signal_perturb (a : Axis m → ℕ) {T : ℝ} (hT : 0 ≤ T) (φ : ℝ) :
    ‖signal a T φ - signal a T 0‖ ≤ 8*T*|φ| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 8*T*|φ|)).mpr fun i => ?_
  have hs := Real.abs_sin_sub_sin_le (φ + 2*π*T^a i) (0 + 2*π*T^a i)
  rw [add_sub_add_right_eq_sub,sub_zero] at hs
  rw [Pi.sub_apply, signal, signal, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*π*T)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) hT) hs
    (abs_nonneg _) (by positivity)

/-- Approximate any sufficiently large target y by a clock parameter
between its norm and twice its norm. The allowed angular perturbation
shrinks two powers faster than the target error. -/
theorem choose_frequencies (m N : ℕ) :
    ∃ (a : Axis m → ℕ) (M : ℝ), ∀ y : Axis m → ℝ, M ≤ ‖y‖ →
      ∃ T : ℝ, ‖y‖ ≤ T ∧ T ≤ 2*‖y‖ ∧
        ∀ φ : ℝ, |φ| ≤ 1 / T^(N+2) → T^N * ‖signal a T φ - y‖ ≤ 1 := by
  let k : Axis m → ℕ := fun i => (Fintype.equivFin _ i).val
  have hk : Function.Injective k := fun i j h =>
    (Fintype.equivFin _).injective (Fin.ext h)
  obtain ⟨C,hC,h⟩ := approximate_waves (N+1) k hk (Fintype.card _) (fun i =>
    (Fintype.equivFin _ i).isLt)
  let a := fun i => (N+1+1)*k i + 1
  refine ⟨a,max 100 (max C (2 * 2^N * C)),fun y hy => ?_⟩
  obtain ⟨hy₁,hy₂,hy₃⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp hy
  have hy₀ : 0 < ‖y‖ := by linarith
  obtain ⟨T, ⟨ht,ht'⟩, happrox⟩ := h y ‖y‖ (by linarith) le_rfl
  have hT : 0 < T := by linarith
  have hT' : T ≤ 2 * ‖y‖ := by linarith
  have h₀ : ‖signal a T 0 - y‖ ≤ C / ‖y‖ ^ (N+1) := by
    unfold signal
    simpa only [a, wave, zero_add] using happrox
  have hc : 0 < C := by linarith
  have h₁ : T^N * ‖signal a T 0 - y‖ ≤ 1 / 2 := by
    calc
      _ ≤ (2 * ‖y‖)^N * (C / ‖y‖^(N+1)) := by gcongr
      _ = 2^N*C/‖y‖ := by rw [mul_pow,pow_succ]; field_simp
      _ ≤ _ := by rw [div_le_div_iff₀ hy₀ (by norm_num)]; linarith
  refine ⟨T,ht,hT',fun φ hφ => ?_⟩
  have h₂ : T^N * ‖signal a T φ - signal a T 0‖ ≤ 1/2 := by
    calc
      _ ≤ T^N * (8*T*(1/T^(N+2))) := by
        exact mul_le_mul_of_nonneg_left ((signal_perturb a hT.le _).trans
          (mul_le_mul_of_nonneg_left hφ (by positivity))) (by positivity)
      _ = 8 / T := by rw [pow_add]; field_simp
      _ ≤ _ := by rw [div_le_div_iff₀ hT (by norm_num)]; linarith
  have hd := dist_triangle (signal a T φ) (signal a T 0) y
  simp only [dist_eq_norm] at hd
  linarith [mul_le_mul_of_nonneg_left hd
    (pow_nonneg hT.le N)]

theorem large_root (P : MvPolynomial (Vars m) ℤ) (e : ℕ) (j : ℤ)
    (h : ¬(roots P e j).Finite) (M : ℝ) :
    ∃ x ∈ roots P e j, M ≤ ‖vector j x‖ := by
  by_contra! hbad
  obtain ⟨N,hN⟩ := exists_nat_gt M
  apply h
  apply (Set.Finite.pi' (fun _ : I m => Set.Finite.pi'
    (fun _ : Fin 4 => Set.finite_Icc (-(N:ℤ)) N))).subset
  intro x hx i l
  have hi := (norm_le_pi_norm (vector j x) (some (i,l))).trans_lt ((hbad _ hx).trans hN)
  change ‖(x i l : ℝ)‖ < (N : ℝ) at hi
  rw [Real.norm_eq_abs,abs_lt] at hi
  exact ⟨by exact_mod_cast hi.1.le, by exact_mod_cast hi.2.le⟩

theorem vector_root {P : MvPolynomial (Vars m) ℤ} {e : ℕ} {j : ℤ} {x : Input m}
    (hx : x ∈ roots P e j) : realValue P e (vector j x) = 0 := by
  have hv : nearest (vector j x) = vector j x := by
    funext i
    rcases i with _|⟨i,l⟩ <;> simp [vector,nearest]
  have hu : unpack (vector j x) = x := by
    funext i l
    simp [unpack,vector]
  have hh := lattice P e (vector j x)
  rw [hv,hu,show round (vector j x none) = j by simp [vector],
    show eval (point e j x) P = 0 from hx,Int.cast_zero] at hh
  exact hh

def test (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D e : ℕ) (T x φ : ℝ) :=
  score none (realValue P e) D T x (signal a T φ)


/-- The two signs, including the narrow band of phases at every
outward hit. All polynomial data and exponents precede the input e. -/
theorem row_signs : ∃ (m : ℕ) (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ)
    (D J : ℕ), 0 < D ∧ 0 < J ∧ ∀ e : ℕ,
    (FiniteRows e → ∀ η : ℝ, 0 < η →
      ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, η ≤ x → ∀ φ : ℝ, test P a D e T x φ ≤ -1) ∧
    (∀ j : ℕ, ¬ Set.Finite {k | U e (Nat.pair j k)} → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧
      ∀ x ∈ Icc (0:ℝ) (cap ((j:ℤ)+1 : ℤ)), ∀ φ : ℝ, |φ| ≤ 1 / T^J → 1 ≤ test P a D e T x φ) := by
  obtain ⟨m,P,hp,himg,hf⟩ := polynomial
  obtain ⟨C,hc,d,hl⟩ := (syntax_real P).polynomial_lipschitz
  let D := 4*d+14
  let N := D+(2*d+1)
  obtain ⟨a,M,hM⟩ := choose_frequencies m N
  refine ⟨m,P,a,D,N+2,by unfold D; omega,by omega,fun e => ⟨?_,?_⟩⟩
  · intro he η hη
    filter_upwards [finite_score hc hl e (integral_gap P e)
      (bounded_labels P e (hp e) ((hf e).mp he)) hη, eventually_ge_atTop (0:ℝ)] with T ht hT
    intro x hx φ
    refine ht _ ?_ x hx
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 10*T)]
    intro i
    rw [signal,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * π * T)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) hT)
  · intro j hrow B
    let j' := (j:ℤ)+1
    have hj : ¬(roots P e j').Finite := by
      intro h
      exact hrow ((himg e j) ▸ h.image column)
    let H : ℝ := 100 + (e:ℝ) + C + 100 * Fintype.card (Axis m)
    obtain ⟨w,hw,hw'⟩ := large_root P e j' hj (max M (max H B))
    obtain ⟨h₁,h₂,h₃⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp hw'
    obtain ⟨T,ht,ht',happrox⟩ := hM _ h₁
    refine ⟨T,h₃.trans ht,fun x hx φ hφ => ?_⟩
    exact near_score hc hl (vector_root hw) (fun i => by
      rcases i with _|⟨i,l⟩
      · exact ⟨j',rfl⟩
      · exact ⟨w i l,rfl⟩) (h₂.trans ht) ht ht' (happrox φ hφ) none hx

/-- The form used by the finite-turn reduction. -/
theorem signs : ∃ (m : ℕ) (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ)
    (D J : ℕ), 0 < D ∧ 0 < J ∧ ∀ e : ℕ,
    (FiniteRows e → ∀ η : ℝ, 0 < η →
      ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, η ≤ x → ∀ φ : ℝ, test P a D e T x φ ≤ -1) ∧
    (¬ FiniteRows e → ∃ γ ∈ Ioc (0:ℝ) 1, ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧
      ∀ x ∈ Icc (0:ℝ) γ, ∀ φ : ℝ, |φ| ≤ 1 / T^J → 1 ≤ test P a D e T x φ) := by
  obtain ⟨m,P,a,D,J,hD,hJ,h⟩ := row_signs
  refine ⟨m,P,a,D,J,hD,hJ,fun e => ⟨(h e).1,fun he => ?_⟩⟩
  obtain ⟨j,hj⟩ := not_forall.mp he
  exact ⟨_,cap_bounds _,(h e).2 j hj⟩

end Stability.Rows
