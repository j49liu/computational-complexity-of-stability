import Stability.AppendixD.Arithmetic.Mass

/-! A sequence of unbounded solutions gives the small values of B.
A fixed infinite row also lets us prescribe a mass for which the limit
of G strictly exceeds the required positive lower bound. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Filter Scale Pulses Rows Topology Rates.Universal

variable {N m e d r : ℕ} {u C : ℝ} {P : Poly m} {Q : ℕ → W m → ℝ}

theorem track_roots (hq : Homogenizes P Q r) (hl : Scalar.PolyLip Q C d)
    (hN : d+3 ≤ N) (hu : 0 < u) {j : ℕ → ℤ} {x : ℕ → Input m}
    (hx : ∀ n, x n ∈ roots P e (j n))
    (hh : ∀ n : ℕ, (n:ℝ) ≤ ‖vector (j n) (x n)‖) :
    ∃ (s : Scale) (T : ℕ → ℝ),
      Tuned s N (fun n => scaled (2*π) (vector (j n) (x n))) T ∧
      s.Growth (fun n => mass m N (T n) - u) (-1) ∧
      s.Growth (fun n => cost Q N e (T n)) (-2) := by
  obtain ⟨s,w,hw,hy,hr⟩ := clock_base hu (scaled_vector_large hh)
  obtain ⟨T,ht⟩ := tune_lattice (N := N) (by omega) hw hy
    (fun _ => vector_lattice _ _)
  refine ⟨s,T,ht,ht.mass_bound (by omega) hy hr,ht.cost_bound hl hN hy ?_⟩
  intro n
  rw [hq.identity,vector_root (hx n),mul_zero]

theorem B_infinite (hp : Representation P) (hq : Homogenizes P Q r) (hl : Scalar.PolyLip Q C d)
    (hN : d+3 ≤ N) (hf : ¬ Plane.Index.FiniteSection e) :
    ∃ D : ℝ, 0 < D ∧ ∃ᶠ T in atTop, B Q N e T ≤ D / T^2 := by
  choose j x hx hh using fun n : ℕ => hp.unbounded hf n
  obtain ⟨s,T,ht,hu,hc⟩ := track_roots hq hl hN (by norm_num : (0:ℝ) < 1) hx hh
  have ha : s.Growth (fun n => readout N (T n) (none : Channel m) - 6 - free m N (T n))
      (-1) := by
    have h := (growth_pi.mp ht.error none).sub ht.calibrate
    apply Growth.congr (h.enlarge (by omega : _ ≤ (-1:ℤ)))
    intro n
    rw [Pi.sub_apply,scaled]
    ring
  have hb : s.Growth (fun n => B Q N e (T n)) (-2) := by
    have h₁ := (hu.pow 2).add (ha.pow 2)
    exact ((h₁.enlarge (by decide : _ ≤ (-2:ℤ))).add hc).scale 4
  have hb' := (hb.mul (ht.time.pow 2)).enlarge (by decide : _ ≤ (0:ℤ))
  obtain ⟨D,hD,hh'⟩ := hb'.bound
  refine ⟨D,hD,ht.large.frequently (Eventually.frequently ?_)⟩
  filter_upwards [ht.large.eventually_gt_atTop 0,hh'] with n hn hg
  rw [zpow_zero,mul_one,Real.norm_eq_abs] at hg
  exact (le_div_iff₀ (by positivity)).mpr ((le_abs_self _).trans hg)

def rowMass (j : ℕ) : ℝ := 1 / (2*(1+49*((j:ℝ)+1)^2))

theorem rowMass_pos (j : ℕ) : 0 < rowMass j := by unfold rowMass; positivity

theorem row_margin (j : ℕ) :
    2 * gamma j < (1 - (2*π-6)^2)*rowMass j -
      (1+(2*π*((j:ℝ)+1))^2)*rowMass j ^ 2 := by
  let A := 1 + 49*((j:ℝ)+1)^2
  have hA : 0 < A := by unfold A; positivity
  have hp : 3/4 ≤ 1 - (2*π-6)^2 := by nlinarith [pi_lt_d2,pi_gt_three]
  have hq : 1+(2*π*((j:ℝ)+1))^2 ≤ A := by
    unfold A
    rw [mul_pow]
    have hh : (2*π)^2 ≤ 49 := by nlinarith [pi_lt_d2,pi_gt_three]
    gcongr
  calc
    _ < 3/4*rowMass j - A*rowMass j^2 := by
      change 2 * (1/(25*A)) < 3/4 * (1/(2*A)) - A * (1/(2*A))^2
      field_simp
      norm_num
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_right hp (rowMass_pos _).le)
      (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

theorem limit_of_difference {s : Scale} {a : ℤ} {f : ℕ → ℝ}
    (h : s.Growth (fun n => f n - u) a) (ha : a < 0) :
    Tendsto f atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h.norm.small ha

theorem G_row (hp : Representation P) (hq : Homogenizes P Q r) (hl : Scalar.PolyLip Q C d)
    (hN : d+3 ≤ N) (j : ℕ) (hf : ¬ Set.Finite {n | U e (Nat.pair j n)}) :
    ∃ᶠ T in atTop, 2 * gamma j ≤ G Q N e T := by
  have hj : ¬(roots P e (j+1)).Finite := by
    intro h
    apply hf
    rw [← hp.columns]
    exact h.image _
  choose x hx hh using fun n : ℕ => large_root P e (j+1) hj n
  obtain ⟨s,T,ht,hu,hc⟩ := track_roots hq hl hN (rowMass_pos j)
    (j := fun _ => j+1) hx hh
  have h₀ : Tendsto (fun n => readout N (T n) (none : Channel m)) atTop (𝓝 (2*π)) := by
    apply limit_of_difference (s := s) _ (by omega : -(N:ℤ) < 0)
    exact growth_pi.mp ht.error none
  have h₁ : Tendsto (fun n => readout N (T n) (some none : Channel m))
      atTop (𝓝 (2*π*((j:ℝ)+1))) := by
    apply limit_of_difference (s := s) _ (by omega : -(N:ℤ) < 0)
    simpa only [Pi.sub_apply,scaled,vector,Option.elim_none,Int.cast_add,
      Int.cast_natCast,Int.cast_one] using growth_pi.mp ht.error (some none)
  have hv := limit_of_difference hu (by decide)
  have hg : Tendsto (fun n => G Q N e (T n)) atTop
      (𝓝 ((1-(2*π-6)^2)*rowMass j - (1+(2*π*((j:ℝ)+1))^2)*rowMass j^2)) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).sub
      ((h₀.sub (tendsto_const_nhds (x := (6:ℝ)))).pow 2)).mul hv).sub
      (((tendsto_const_nhds (x := (1:ℝ))).add (h₁.pow 2)).mul (hv.pow 2))
    simpa only [G,sub_zero] using h.sub (hc.small (by decide))
  exact ht.large.frequently ((hg.eventually_const_lt (row_margin j)).mono
    fun _ h => h.le).frequently

end Stability.Isolation.Arithmetic
