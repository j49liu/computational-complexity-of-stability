import Stability.Section03.Score

/-! The finite-row sign for the actual pulse frequencies. -/
noncomputable section
namespace Stability.Rows
open MvPolynomial Pulses Real Filter

abbrev Axis (m : ℕ) := Option (I m × Fin 4)
variable {m : ℕ}

def realValue (P : MvPolynomial (Vars m) ℤ) (e : ℕ) (h : Axis m → ℝ) :=
  eval₂Hom (Int.castRingHom ℝ) (fun i => Option.elim i (e:ℝ) h) P

theorem syntax_real (P : MvPolynomial (Vars m) ℤ) : Scalar.SineRing (realValue P) := by
  unfold realValue
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa using (Scalar.SineRing.const (ι := Axis m) c)
  | add P Q ih ik =>
    simpa only [map_add] using ih.add ik
  | mul_X P i ih =>
    cases i with
    | none => simpa using ih.mul Scalar.SineRing.param
    | some i => simpa using ih.mul (Scalar.SineRing.coord i)

def unpack (h : Axis m → ℝ) (i : I m) (l : Fin 4) := round (h (some (i,l)))

def vector (j : ℤ) (x : Input m) (i : Axis m) : ℝ :=
  Option.elim i (j:ℝ) (fun u => x u.1 u.2)

theorem lattice (P : MvPolynomial (Vars m) ℤ) (e : ℕ) (h : Axis m → ℝ) :
    realValue P e (nearest h) = (eval (point e (round (h none)) (unpack h)) P : ℤ) := by
  let g := point e (round (h none)) (unpack h)
  have hv : (Int.castRingHom ℝ) ∘ g = fun i => Option.elim i (e:ℝ) (nearest h) := by
    funext i
    rcases i with _|(_|⟨i,l⟩) <;> simp [g,point,unpack,nearest]
  have hh := eval₂_comp (Int.castRingHom ℝ) g P
  rw [hv] at hh
  exact hh.symm

theorem integral_gap (P : MvPolynomial (Vars m) ℤ) (e : ℕ) (h : Axis m → ℝ) :
    |realValue P e (nearest h)| < 1 → realValue P e (nearest h) = 0 := by
  rw [lattice,abs_lt]
  generalize eval (point e (round (h none)) (unpack h)) P = z
  rintro ⟨hl,hr⟩
  have h₁ : -1 < z := by exact_mod_cast hl
  have h₂ : z < 1 := by exact_mod_cast hr
  exact_mod_cast (show z = 0 by omega)

theorem bounded_labels (P : MvPolynomial (Vars m) ℤ) (e : ℕ)
    (hp : ∀ j x, x ∈ roots P e j → 0 < j)
    (hf : ∀ j : ℕ, (roots P e (j+1)).Finite) (B : ℝ) :
    ∃ A : ℝ, ∀ h, |nearest h none| ≤ B → realValue P e (nearest h) = 0 → ‖nearest h‖ ≤ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt B
  have hs := (Set.finite_Iic N).biUnion fun j _ =>
    (hf j).image (fun x => ‖vector (j+1) x‖)
  obtain ⟨A,hA⟩ := hs.bddAbove
  refine ⟨A,fun h hb hz => hA ?_⟩
  rw [lattice,Int.cast_eq_zero] at hz
  have hx : unpack h ∈ roots P e (round (h none)) := hz
  have hj := hp _ _ hx
  obtain ⟨j,hj'⟩ : ∃ j : ℕ, round (h none) = (j:ℤ)+1 :=
    ⟨(round (h none)-1).toNat,by omega⟩
  rw [hj'] at hx
  change |(round (h none):ℝ)| ≤ B at hb
  rw [hj',Int.cast_add,Int.cast_natCast,Int.cast_one] at hb
  have hn : j ≤ N := by
    exact_mod_cast (show (j:ℝ) ≤ N by linarith [le_abs_self ((j:ℝ)+1)])
  refine Set.mem_iUnion₂.mpr ⟨j,hn,unpack h,hx,congrArg norm ?_⟩
  funext i
  rcases i with _|⟨i,l⟩
  · change ((j:ℤ)+1:ℤ) = (round (h none):ℝ)
    rw [hj']
  · rfl

def signal (a : Axis m → ℕ) (T φ : ℝ) (i : Axis m) :=
  2 * π * T * sin (φ + 2 * π * T ^ a i)

/-- The same exponent works for every index and every choice of the
frequencies. No separation of the frequencies is used in this direction. -/
theorem inward (P : MvPolynomial (Vars m) ℤ) (hp : ∀ e j x, x ∈ roots P e j → 0 < j) :
    ∃ D : ℕ, ∀ e, (∀ j : ℕ, (roots P e (j+1)).Finite) →
      ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ (a : Axis m → ℕ) (φ x : ℝ), η ≤ x →
        score none (realValue P e) D T x (signal a T φ) ≤ -1 := by
  obtain ⟨C,hc,d,hl⟩ := (syntax_real P).polynomial_lipschitz
  refine ⟨4*d+14,fun e hf η hη => ?_⟩
  filter_upwards [finite_score hc hl e (integral_gap P e) (bounded_labels P e (hp e) hf) hη,
    eventually_ge_atTop (0:ℝ)] with T ht hT
  intro a φ x hx
  refine ht _ ?_ x hx
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 10*T)]
  intro i
  rw [signal,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * π * T)]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) hT)

end Stability.Rows
