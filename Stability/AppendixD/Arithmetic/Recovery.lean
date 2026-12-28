import Stability.AppendixD.Arithmetic.Phase

/-! Recovery of a lattice point along a sequence with bounded penalty. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Filter Scale Pulses Rows Topology

variable {ι : Type} [Fintype ι] {s : Scale} {N e m : ℕ}

theorem rounded_gap {f : ℕ → ℝ} {p : ℕ} {a : ℤ} (ha : 2*a = -↑p)
    (hf : ∀ᶠ n in atTop, s.t n ^ p * gap (f n) ≤ 1) :
    s.Growth (fun n => f n - round (f n)) a := by
  apply Growth.cosLower
  have hu : s.Growth (fun n => s.t n ^ p * gap (f n)) 0 := by
    apply (s.constant 1).leAbs
    filter_upwards [s.pos,hf] with n hn hh
    rwa [abs_of_nonneg (mul_nonneg (pow_nonneg hn.le _) (gap_nonneg _))]
  rw [ha]
  simpa [gap] using hu.removePower

theorem cost_consequences {Q : ℕ → (ι → ℝ) → ℝ}
    (hc : ∀ᶠ n in atTop, cost Q N e (s.t n) ≤ 1) :
    s.Growth (fun n => Q e (readout N (s.t n))) (-1) ∧
    ∃ k : ℕ → ι → ℤ, s.Growth
      (fun n i => readout N (s.t n) i - 2*π*k n i) (-↑N) := by
  have hb : ∀ᶠ n in atTop, (s.t n * Q e (readout N (s.t n))) ^ 2 ≤ 1 ∧
      initial ι N (s.t n) ≤ 1 ∧ ∀ i : ι, localCost i N (s.t n) ≤ 1 := by
    filter_upwards [s.pos,hc] with n hn hh
    have hi := initial_nonneg ι N hn.le
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => localCost_nonneg (i : ι) N hn.le)
    have hq := sq_nonneg (s.t n * Q e (readout N (s.t n)))
    unfold cost at hh
    refine ⟨by linarith,by linarith,fun i => ?_⟩
    have h := Finset.single_le_sum (f := fun j : ι => localCost j N (s.t n))
      (fun j _ => localCost_nonneg j N hn.le) (Finset.mem_univ i)
    linarith
  constructor
  · have hu : s.Growth (fun n => s.t n ^ 1 * Q e (readout N (s.t n))) 0 := by
      apply ((s.constant 1).enlarge (by decide : (0:ℤ) ≤ 2*0)).sqBound
      simpa using hb.mono fun _ h => h.1
    simpa [gap] using hu.removePower
  let w := fun n => round (fast N (s.t n))
  have hw : NearInteger s ι N s.t w :=
    ⟨s.unit,rounded_gap (p := 2*(3*N*(base ι+1))) (by unfold originOrder; omega)
      (hb.mono fun _ h => h.2.1)⟩
  let l := fun (i : ι) n => round (low i N (s.t n))
  let k := fun n (i : ι) => round (high i N (s.t n)) - translation i (w n) (l i n)
  refine ⟨k,growth_pi.mpr fun i => hw.readout_estimate i (l i) (fun n => k n i) ?_ ?_⟩
  · apply rounded_gap (p := 4*N) (by omega)
    filter_upwards [s.pos,hb] with n hn hh
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hn.le _) (gap_nonneg _))) (hh.2.2 i)
  have hh : s.Growth (fun n => high i N (s.t n) - round (high i N (s.t n))) (-3*↑N) := by
    apply rounded_gap (p := 6*N) (by omega)
    filter_upwards [s.pos,hb] with n hn hh
    exact le_trans (le_add_of_nonneg_left
      (mul_nonneg (pow_nonneg hn.le _) (gap_nonneg _))) (hh.2.2 i)
  apply ((hh.enlarge (by omega : -3*(N:ℤ) ≤ -N)).sub
    ((hw.remainder i).enlarge (by omega))).congr
  intro n
  have he := phase_identity i (w n) (l i n) (k n i) N (s.t n)
  unfold k at *
  rw [add_sub_cancel] at he
  linarith

theorem mass_growth (hm : ∀ᶠ n in atTop, mass m N (s.t n) ≤ 2) :
    s.Growth (fun n => (readout N (s.t n) : W m)) 1 := by
  apply Asymptotics.IsBigO.of_norm_left
  apply ((s.unit.scale 2).enlarge (by decide : (1:ℤ) ≤ 2*1)).sqBound
  filter_upwards [s.pos,hm] with n hn hh
  exact (norm_sq_le_size _).trans ((div_le_iff₀ hn).mp hh)

variable {P : Poly m} {Q : ℕ → W m → ℝ} {C : ℝ} {d r : ℕ}

theorem recover (hq : Homogenizes P Q r) (hl : Scalar.PolyLip Q C d) (hN : d+3 ≤ N)
    (hc : ∀ᶠ n in atTop, cost Q N e (s.t n) ≤ 1)
    (hm : ∀ᶠ n in atTop, mass m N (s.t n) ≤ 2)
    (h₀ : ∀ᶠ n in atTop, readout N (s.t n) (none : Channel m) ∈ Set.Icc (9/2) (15/2)) :
    ∃ x : ℕ → V m, (∀ n, nearest (x n) = x n) ∧
      (∀ᶠ n in atTop, realValue P e (x n) = 0) ∧
      Tendsto (fun n => (readout N (s.t n) : W m) - scaled (2*π) (x n)) atTop (𝓝 0) := by
  obtain ⟨hu,k,hk⟩ := cost_consequences hc
  let x := fun n (i : Axis m) => (k n (some i):ℝ)
  have hfix : ∀ n, nearest (x n) = x n := by
    intro n
    ext i
    simp [nearest,x]
  have h₁ : ∀ᶠ n in atTop, k n none = 1 := by
    have ht := ((growth_pi.mp hk none).small (by omega)).eventually (Ioo_mem_nhds
      (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num))
    filter_upwards [ht,h₀] with n hn hh
    rcases hn with ⟨hn₁,hn₂⟩
    rcases hh with ⟨hh₁,hh₂⟩
    have hp := Real.pi_gt_three
    rcases lt_trichotomy (k n none) 1 with h|h|h
    · have ha : (k n none:ℝ) ≤ 0 := by exact_mod_cast (show k n none ≤ 0 by omega)
      nlinarith
    · exact h
    · have ha : 2 ≤ (k n none:ℝ) := by exact_mod_cast (show 2 ≤ k n none by omega)
      nlinarith
  have hd : s.Growth
      (fun n => (readout N (s.t n) : W m) - scaled (2*π) (x n)) (-↑N) := by
    apply hk.eventuallyEq
    filter_upwards [h₁] with n hn
    ext i
    cases i
    · simp [scaled,hn]
    · rfl
  have hh := mass_growth hm
  have hy : s.Growth (fun n => scaled (2*π) (x n)) 1 :=
    (hh.sub (hd.enlarge (by omega))).congr fun _ => sub_sub_cancel _ _
  have hz := (poly_difference (e := e) hl hh hy hd).enlarge (by omega : ↑d + -↑N ≤ (-1:ℤ))
  have hq' : s.Growth (fun n => Q e (scaled (2*π) (x n))) (-1) :=
    (hu.sub hz).congr fun _ => sub_sub_cancel _ _
  refine ⟨x,hfix,?_,hd.small (by omega)⟩
  have ht := (hq'.small (by decide)).div_const ((2*π)^r)
  rw [zero_div] at ht
  filter_upwards [ht.eventually (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num)
    (show (0:ℝ) < 1 by norm_num))] with n hn
  rw [hq.identity,mul_div_cancel_left₀ _ (by positivity)] at hn
  rw [← hfix n]
  apply integral_gap
  rw [hfix n,abs_lt]
  exact hn

end Stability.Isolation.Arithmetic
