import Stability.AppendixD.Arithmetic.Recovery

/-! In the finite cases, small penalty and positive mass would force
a bounded sequence of witnesses to have unbounded squared norm. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Filter Scale Pulses Rows Topology

variable {s : Scale} {N e m d r : ℕ} {P : Poly m} {Q : ℕ → W m → ℝ} {C η T : ℝ}

theorem B_nonneg (Q : ℕ → W m → ℝ) (N e : ℕ) {T : ℝ} (hT : 0 < T) :
    0 ≤ B Q N e T := by
  unfold B
  have := cost_nonneg Q N e hT.le
  positivity

theorem mass_nonneg (m N : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ mass m N T := by
  unfold mass size
  positivity

theorem G_main (Q : ℕ → W m → ℝ) (N e : ℕ) {T : ℝ} (hT : 0 < T) :
    G Q N e T + cost Q N e T ≤ mass m N T - mass m N T ^ 2 := by
  have h₀ := mul_nonneg (sq_nonneg (readout N T (none : Channel m)-6)) (mass_nonneg m N hT)
  have h₁ := mul_nonneg (sq_nonneg (readout N T (some none : Channel m))) (sq_nonneg (mass m N T))
  unfold G
  linarith

theorem G_upper (Q : ℕ → W m → ℝ) (N e : ℕ) {T : ℝ} (hT : 0 < T) :
    G Q N e T ≤ 1/4 := by
  linarith [G_main Q N e hT,cost_nonneg Q N e hT.le,sq_nonneg (mass m N T - 1/2)]

theorem G_detect (hT : 0 < T) (hη : 0 < η) (hG : η < G Q N e T) :
    cost Q N e T ≤ 1 ∧ mass m N T ≤ 2 ∧ η ≤ mass m N T ∧
    readout N T (none : Channel m) ∈ Set.Icc (9/2) (15/2) ∧
    |readout N T (some none : Channel m)| ≤ 1/η+1 := by
  let u := mass m N T
  let x := readout N T (none : Channel m)
  let y := readout N T (some none : Channel m)
  have hu : 0 ≤ u := mass_nonneg m N hT
  have hc := cost_nonneg Q N e hT.le
  have hg : η + cost Q N e T < u - u^2 :=
    lt_of_lt_of_le (add_lt_add_left hG _) (G_main Q N e hT)
  have hηu : η ≤ u := by linarith [sq_nonneg u]
  have h1 : u ≤ 1 := by nlinarith
  have hi : (1 - (x-6)^2) * u - (1+y^2) * u^2 - cost Q N e T > η := hG
  have hx : 0 < 1 - (x-6)^2 := by
    apply pos_of_mul_pos_left _ hu
    linarith [mul_nonneg (by positivity : 0 ≤ 1+y^2) (sq_nonneg u)]
  have hy : y^2 * u < 1 := by
    apply lt_of_mul_lt_mul_right _ hu
    nlinarith [mul_nonneg (sq_nonneg (x-6)) hu]
  refine ⟨by nlinarith,show u ≤ 2 by linarith,hηu,
    show x ∈ Set.Icc (9/2) (15/2) from ⟨by nlinarith,by nlinarith⟩,?_⟩
  have hy' : y^2 ≤ 1/η :=
    (le_div_iff₀ hη).mpr ((mul_le_mul_of_nonneg_left hηu (sq_nonneg y)).trans hy.le)
  change |y| ≤ _
  nlinarith [sq_abs y,sq_nonneg (|y|-1)]

theorem B_detect (hT : 0 < T) (hB : B Q N e T < 1) :
    cost Q N e T ≤ 1 ∧ mass m N T ≤ 2 ∧ 1/2 ≤ mass m N T ∧
    readout N T (none : Channel m) ∈ Set.Icc (9/2) (15/2) := by
  have hc := cost_nonneg Q N e hT.le
  have hf : |free m N T| ≤ 1 := abs_sin_le_one _
  rw [abs_le] at hf
  have h₁ := sq_nonneg (mass m N T-1)
  have h₂ := sq_nonneg (readout N T (none : Channel m)-6-free m N T)
  unfold B at hB
  have hx : (readout N T (none : Channel m)-6-free m N T)^2 < 1/4 := by linarith
  rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num] at hx
  rw [sq_lt_sq,abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_lt] at hx
  exact ⟨by linarith,by nlinarith,by nlinarith,by linarith,by linarith⟩

theorem select_scale {p : ℝ → Prop} (hp : ∃ᶠ T in atTop, p T) :
    ∃ s : Scale, ∀ᶠ n in atTop, p (s.t n) := by
  choose t ht h using fun n : ℕ => frequently_atTop.mp hp n
  exact ⟨⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop⟩,Eventually.of_forall h⟩

theorem bounded_impossible (x : ℕ → V m)
    (ht : Tendsto (fun n => (readout N (s.t n) : W m) - scaled (2*π) (x n)) atTop (𝓝 0))
    (hη : 0 < η) (hu : ∀ᶠ n in atTop, η ≤ mass m N (s.t n))
    (A : ℝ) (hx : ∀ᶠ n in atTop, ‖x n‖ ≤ A) : False := by
  let R := 1 + 2*π*(1+|A|)
  let M := 1 + (Fintype.card (Channel m):ℝ)*R^2
  have hb := ht.norm.eventually (gt_mem_nhds (show ‖(0 : W m)‖ < 1 by simp))
  obtain ⟨n,⟨hn,hx'⟩,ht',hu'⟩ :=
    ((hb.and hx).and ((s.large.eventually (eventually_gt_atTop (M/η))).and hu)).exists
  have hs : ‖scaled (2*π) (x n)‖ ≤ 2*π*(1+|A|) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    cases i with
    | none =>
      rw [scaled,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by simp)
    | some i =>
      rw [scaled,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (by
        linarith [le_abs_self A])) (by positivity)
  have hh : ‖(readout N (s.t n) : W m)‖ ≤ R := by
    unfold R
    linarith [norm_le_norm_sub_add (readout N (s.t n)) (scaled (2*π) (x n))]
  have hp : 0 < s.t n := lt_trans (show 0 < M/η by unfold M; positivity) ht'
  exact ((div_lt_iff₀ hη).mp ht').not_ge (by
    rw [mul_comm]
    exact ((le_div_iff₀ hp).mp hu').trans (size_bound hh))


theorem B_finite (hp : Representation P) (hq : Homogenizes P Q r) (hl : Scalar.PolyLip Q C d)
    (hN : d+3 ≤ N) (hf : Plane.Index.FiniteSection e) :
    ∀ᶠ T in atTop, 1 ≤ B Q N e T := by
  by_contra hn
  obtain ⟨s,hs⟩ := select_scale (not_eventually.mp hn)
  have hb := (s.pos.and hs).mono fun _ h => B_detect h.1 (lt_of_not_ge h.2)
  obtain ⟨x,hx,hz,ht⟩ := recover hq hl hN (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2.1) (hb.mono fun _ h => h.2.2.2)
  obtain ⟨A,hA⟩ := hp.bounded hf
  apply bounded_impossible x ht (by norm_num : (0:ℝ) < 1/2) (hb.mono fun _ h => h.2.2.1) A
  filter_upwards [hz] with n hn
  rw [← hx n]
  exact hA _ (by rwa [hx])

theorem G_rows (hp : Representation P) (hq : Homogenizes P Q r) (hl : Scalar.PolyLip Q C d)
    (hN : d+3 ≤ N) (hf : FiniteRows e) (hη : 0 < η) :
    ∀ᶠ T in atTop, G Q N e T ≤ η := by
  by_contra hn
  obtain ⟨s,hs⟩ := select_scale (not_eventually.mp hn)
  have hb := (s.pos.and hs).mono fun _ h => G_detect h.1 hη (lt_of_not_ge h.2)
  obtain ⟨x,hx,hz,ht⟩ := recover hq hl hN (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2.1) (hb.mono fun _ h => h.2.2.2.1)
  obtain ⟨A,hA⟩ := bounded_labels P e (hp.labels e) ((hp.rows e).mp hf) (1/η+2)
  apply bounded_impossible x ht hη (hb.mono fun _ h => h.2.2.1) A
  have hb' := ht.norm.eventually (gt_mem_nhds (show ‖(0 : W m)‖ < 1 by simp))
  filter_upwards [hz,hb,hb'] with n hz' hh hh'
  rw [← hx n]
  apply hA _ _ (by rwa [hx])
  rw [hx]
  have hd := (norm_le_pi_norm _ (some none)).trans_lt hh'
  rw [Pi.sub_apply,scaled,Real.norm_eq_abs] at hd
  have hy := hh.2.2.2.2
  have hu := abs_sub_abs_le_abs_sub (2*π*x n none) (readout N (s.t n) (some none : Channel m))
  rw [abs_sub_comm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)] at hu
  nlinarith [Real.pi_gt_three,abs_nonneg (x n none)]

end Stability.Isolation.Arithmetic
