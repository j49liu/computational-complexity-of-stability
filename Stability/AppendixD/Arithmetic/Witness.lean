import Stability.AppendixD.Arithmetic.Phase

/-! Tuning at an integer base. Each scaled target contributes one
fractional part. The additional phase makes the second square of B
small without placing a nonrational coefficient in the test. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Filter Scale Pulses Rows Topology

variable {ι : Type} [Fintype ι] {s : Scale} {N m : ℕ} {T : ℕ → ℝ} {w : ℕ → ℤ}

def calibration : ℝ := arcsin (2*π-6)/(2*π)

def target (s : Scale) (N : ℕ) (i : ι) (k : ℕ → ℤ) (n : ℕ) : ℝ :=
  (k n : ℝ) / (((exponent (some i):ℝ)+2)*s.t n ^ (3*N))

theorem calibration_bound (l : ℕ → ℤ)
    (ht : s.Growth
      (fun n => T n ^ freq N (none : Option (Channel m)) - l n - calibration) (-↑(12*N:ℕ))) :
    s.Growth (fun n => free m N (T n) - (2*π-6)) (-↑N) := by
  have hv : sin (2*π*calibration) = 2*π-6 := by
    unfold calibration
    rw [mul_div_cancel₀ _ (by positivity)]
    exact sin_arcsin (by linarith [pi_gt_three]) (by linarith [pi_lt_d2])
  apply ((ht.scale (2*π)).abs.enlarge (by omega : -↑(12*N:ℕ) ≤ -(N:ℤ))).leAbs
  filter_upwards with n
  unfold free
  rw [sin_period _ (l n),← hv,mul_sub _ _ calibration]
  exact abs_sin_sub_sin_le _ _

theorem fast_bound (ι : Type) [Fintype ι] (hN : 0 < N) (hw : ∀ n, (w n:ℝ) = s.t n)
    (ht : s.Growth T 1) (hd : s.Growth (fun n => T n - s.t n) (-↑(3*N*(base ι+6):ℕ))) :
    NearInteger s ι N T (fun n => w n ^ (3*N)) ∧
      s.Growth (fun n => initial ι N (T n)) (-2) := by
  have he : s.Growth (fun n => fast N (T n) - ((w n^(3*N):ℤ):ℝ)) (originOrder ι N-2) := by
    have h₁ := ht.powDiff s.unit hd (3*N)
    have h₂ : -↑(3*N*(base ι+6):ℕ)+↑(3*N:ℕ) ≤ originOrder ι N - 2 := by
      unfold originOrder
      rw [Nat.mul_add _ (base ι) 6,Nat.mul_add _ (base ι) 1]
      omega
    apply (h₁.enlarge h₂).congr
    intro n
    rw [Int.cast_pow,hw]
    rfl
  refine ⟨⟨ht,he.enlarge (by omega)⟩,?_⟩
  have hu := (ht.pow (2*(3*N*(base ι+1)))).mul he.cosUpper
  apply Growth.congr (hu.enlarge (by unfold originOrder; omega : _ ≤ (-2:ℤ)))
  intro n
  unfold initial
  rw [gap_period _ (w n^(3*N))]
  rfl

theorem target_bound (i : ι) {k : ℕ → ℤ} (hk : s.Growth (fun n => (k n:ℝ)) 1) (N : ℕ) :
    s.Growth (target s N i k) (1-3*(N:ℤ)) := by
  let p := (exponent (some i):ℝ)+2
  have h := (hk.mul (s.zpower (-↑(3*N:ℕ)))).scale p⁻¹
  apply (h.enlarge (by omega : (1:ℤ)+ -↑(3*N:ℕ) ≤ 1-3*N)).congr
  intro n
  rw [zpow_neg,zpow_natCast]
  unfold p target
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

theorem target_error (i : ι) (hN : 2 ≤ N) (hw : ∀ n, (w n:ℝ) = s.t n)
    (hb : NearInteger s ι N T (fun n => w n ^ (3*N)))
    {k l : ℕ → ℤ} (hk : s.Growth (fun n => (k n:ℝ)) 1)
    (hl : s.Growth (fun n => low i N (T n)-l n-target s N i k n) (-↑(12*N:ℕ))) :
    s.Growth (fun n => readout N (T n) i - 2*π*k n) (-↑N) ∧
      s.Growth (fun n => localCost i N (T n)) (-2) := by
  let p := (exponent (some i):ℝ)+2
  let a := fun n => w n ^ (3*N)
  have hz : s.Growth (fun n => low i N (T n)-l n) (1-3*(N:ℤ)) :=
    ((hl.enlarge (by omega : -↑(12*N:ℕ) ≤ 1-3*(N:ℤ))).add (target_bound i hk N)).congr
      fun n => sub_add_cancel _ _
  have he : s.Growth (fun n => phaseError i (a n) (l n) (k n) N (T n)) (-9*(N:ℤ)) := by
    have hu := (hb.size.scale p).mul hl
    apply Growth.eventuallyEq (hu.enlarge (by omega : _ ≤ -9*(N:ℤ)))
    filter_upwards [s.pos] with n hn
    unfold phaseError a p target
    rw [Int.cast_pow,hw]
    field_simp
  have hy : s.Growth (fun n => high i N (T n) - ((translation i (a n) (l n)+k n:ℤ):ℝ))
      (-6*(N:ℤ)) := by
    apply ((hb.remainder i).add (he.enlarge (by omega))).congr
    exact fun n => (phase_identity i _ _ _ _ _).symm
  refine ⟨hb.readout_estimate i l k (hz.enlarge (by omega)) (he.enlarge (by omega)),?_⟩
  have h₁ := (hb.time.pow (4*N)).mul hz.cosUpper
  have h₂ := (hb.time.pow (6*N)).mul hy.cosUpper
  apply Growth.congr ((h₁.enlarge (by omega : _ ≤ (-2:ℤ))).add (h₂.enlarge (by omega)))
  intro n
  unfold localCost
  rw [gap_period (low i N (T n)) (l n),gap_period (high i N (T n))
    (translation i (a n) (l n)+k n)]
  rfl


structure Tuned (s : Scale) (N : ℕ) (Y : ℕ → W m) (T : ℕ → ℝ) : Prop where
  le : ∀ n, s.t n ≤ T n
  time : s.Growth T 1
  displacement : s.Growth (fun n => T n - s.t n) 0
  error : s.Growth (fun n => readout N (T n) - Y n) (-↑N)
  calibrate : s.Growth (fun n => free m N (T n) - (2*π-6)) (-↑N)
  first : s.Growth (fun n => initial (Channel m) N (T n)) (-2)
  sum : s.Growth (fun n => ∑ i : Channel m, localCost i N (T n)) (-2)

theorem tune_lattice (hN : 2 ≤ N) (hw : ∀ n, (w n:ℝ) = s.t n)
    {Y : ℕ → W m} (hy : s.Growth Y 1)
    (hi : ∀ n i, ∃ k : ℤ, Y n i = 2*π*k) :
    ∃ T : ℕ → ℝ, Tuned s N Y T := by
  choose k hk using hi
  let z := fun i : Option (Channel m) => Option.elim i
    (fun _ : ℕ => calibration) (fun j => target s N j (fun n => k n j))
  have hn : 0 < N := by omega
  have hr : Function.Injective (rank (ι := Channel m)) :=
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
  obtain ⟨T,ht,hd,hl⟩ := s.tune rank (freq N) hr (3*N*(base (Channel m)+6)) (12*N)
    (freq_min hn) (freq_gap hn) z
  have h₀ : s.Growth (fun n => T n - s.t n) 0 := hd.enlarge (by omega)
  have h₁ : s.Growth T 1 :=
    ((h₀.enlarge (by decide : (0:ℤ) ≤ 1)).add s.unit).congr fun _ => sub_add_cancel _ _
  obtain ⟨hb,hfirst⟩ := fast_bound (Channel m) hn hw h₁ hd
  have hch (i : Channel m) :
      s.Growth (fun n => readout N (T n) i - Y n i) (-↑N) ∧
        s.Growth (fun n => localCost i N (T n)) (-2) := by
    obtain ⟨l,hl'⟩ := hl (some i)
    have hk' : s.Growth (fun n => (k n i:ℝ)) 1 := by
      apply ((growth_pi.mp hy i).scale (2*π)⁻¹).congr
      intro n
      rw [hk,inv_mul_cancel_left₀ (by positivity)]
    have hl'' : s.Growth (fun n => low i N (T n)-l n-target s N i (fun n => k n i) n)
        (-↑(12*N:ℕ)) := by
      unfold low fast
      simp only [← pow_mul]
      exact hl'
    obtain ⟨hread,hlocal⟩ := target_error i hN hw hb hk' hl''
    exact ⟨hread.congr fun n => by rw [hk],hlocal⟩
  obtain ⟨l,hl'⟩ := hl none
  exact ⟨T,ht,h₁,h₀,growth_pi.mpr (fun i => (hch i).1),calibration_bound l hl',hfirst,
    growth_sum (X := fun n i => localCost (i : Channel m) N (T n)) fun i => (hch i).2⟩

end Stability.Isolation.Arithmetic
