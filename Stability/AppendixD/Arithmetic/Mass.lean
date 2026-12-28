import Stability.AppendixD.Arithmetic.Witness

/-! The integer part of the clock fixes the limiting mass independently
of the unbounded sequence of lattice points. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Filter Scale Pulses Rows Topology

variable {s : Scale} {N m e d : ℕ} {T : ℕ → ℝ} {u C : ℝ}
variable {Q : ℕ → W m → ℝ} {Y : ℕ → W m}

theorem clock_base (hu : 0 < u) (hy : Tendsto (fun n => ‖Y n‖) atTop atTop) :
    ∃ (s : Scale) (w : ℕ → ℤ), (∀ n, (w n:ℝ) = s.t n) ∧
      s.Growth Y 1 ∧ s.Growth (fun n => size (Y n) - u*s.t n) 0 := by
  let w := fun n => ⌈size (Y n) / u⌉
  have hr : Tendsto (fun n => size (Y n)) atTop atTop :=
    tendsto_atTop_mono (fun _ => norm_sq_le_size _)
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hy)
  let s : Scale := ⟨fun n => (w n:ℝ),tendsto_atTop_mono
    (fun _ => Int.le_ceil _) (hr.atTop_div_const hu)⟩
  have hs (n : ℕ) : size (Y n) ≤ u*s.t n := by
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp (Int.le_ceil _)
  refine ⟨s,w,fun _ => rfl,?_,?_⟩
  · apply Asymptotics.IsBigO.of_norm_left
    apply ((s.unit.scale u).enlarge (by decide : (1:ℤ) ≤ 2*1)).sqBound
    exact Eventually.of_forall fun n => (norm_sq_le_size _).trans (hs n)
  apply (s.constant u).leAbs
  filter_upwards with n
  have hh : s.t n < size (Y n)/u+1 := Int.ceil_lt_add_one _
  have ht := (lt_div_iff₀ hu).mp (show s.t n-1 < size (Y n)/u by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith [hs n]⟩

theorem Tuned.large (ht : Tuned s N Y T) : Tendsto T atTop atTop :=
  tendsto_atTop_mono ht.le s.large

theorem Tuned.readout_growth (ht : Tuned s N Y T) (hy : s.Growth Y 1) :
    s.Growth (fun n => (readout N (T n) : W m)) 1 :=
  ((ht.error.enlarge (by omega : -(N:ℤ) ≤ 1)).add hy).congr fun _ => sub_add_cancel _ _

theorem Tuned.cost_bound (hl : Scalar.PolyLip Q C d)
    (hN : d+3 ≤ N) (ht : Tuned s N Y T) (hy : s.Growth Y 1) (hz : ∀ n, Q e (Y n) = 0) :
    s.Growth (fun n => cost Q N e (T n)) (-2) := by
  have hdiff := poly_difference (e := e) hl (ht.readout_growth hy) hy ht.error
  have hq' : s.Growth (fun n => Q e (readout N (T n))) (-2) := by
    apply Growth.congr (hdiff.enlarge (by omega : _ ≤ (-2:ℤ)))
    intro n
    rw [hz,sub_zero]
  have h := (ht.time.mul hq').pow 2
  exact ((h.enlarge (by decide : _ ≤ (-2:ℤ))).add ht.first).add ht.sum

theorem Tuned.size_bound (hN : 1 ≤ N) (ht : Tuned s N Y T) (hy : s.Growth Y 1) :
    s.Growth (fun n => size (readout N (T n) : W m) - size (Y n)) 0 := by
  let X := fun n => (readout N (T n) : W m)
  have hx : s.Growth X 1 := ht.readout_growth hy
  have hi (i : Channel m) : s.Growth (fun n => X n i ^ 2 - Y n i ^ 2) 0 := by
    have h := (growth_pi.mp (hx.add hy) i).mul (growth_pi.mp ht.error i)
    apply Growth.congr (h.enlarge (by omega : _ ≤ (0:ℤ)))
    intro n
    change (X n i + Y n i) * (X n i - Y n i) = _
    ring
  apply (growth_sum (X := fun n (i : Channel m) => X n i ^ 2 - Y n i ^ 2) hi).congr
  intro n
  rw [Finset.sum_sub_distrib]
  unfold size X
  ring

theorem Tuned.mass_bound (hN : 1 ≤ N) (ht : Tuned s N Y T) (hy : s.Growth Y 1)
    (hr : s.Growth (fun n => size (Y n) - u*s.t n) 0) :
    s.Growth (fun n => mass m N (T n) - u) (-1) := by
  have h₁ : s.Growth (fun n => size (readout N (T n) : W m) - u*T n) 0 := by
    apply (((ht.size_bound hN hy).add hr).sub (ht.displacement.scale u)).congr
    intro n
    ring
  apply h₁.divTime.abs.leAbs
  filter_upwards [s.pos] with n hn
  have hp := hn.trans_le (ht.le n)
  unfold mass
  have eq (a : ℝ) : a / T n - u = (a-u*T n)/T n := by field_simp
  rw [eq,abs_div,abs_div,abs_of_pos hp,abs_of_pos hn]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hn (ht.le n)

theorem scaled_vector_large {j : ℕ → ℤ} {x : ℕ → Input m}
    (hh : ∀ n : ℕ, (n:ℝ) ≤ ‖vector (j n) (x n)‖) :
    Tendsto (fun n => ‖scaled (2*π) (vector (j n) (x n))‖) atTop atTop := by
  refine tendsto_atTop_mono (fun n => (hh n).trans ?_) tendsto_natCast_atTop_atTop
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply le_trans _ (norm_le_pi_norm _ (some i))
  rw [scaled,norm_mul,Real.norm_eq_abs (2*π),abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [pi_gt_three])

theorem vector_lattice (j : ℤ) (x : Input m) (i : Channel m) :
    ∃ k : ℤ, scaled (2*π) (vector j x) i = 2*π*k := by
  rcases i with _|(_|⟨u,v⟩)
  · exact ⟨1,by simp [scaled]⟩
  · exact ⟨j,rfl⟩
  · exact ⟨x u v,rfl⟩

end Stability.Isolation.Arithmetic
