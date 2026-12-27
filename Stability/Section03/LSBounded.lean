import Stability.Section03.LSReturns

/-! Lemma 3.5. We measure the lifted clock angle in turns, so a
section occurs at every integer. The estimates are imposed only on
finite live intervals. All forward images of a bounded set then
admit a common bound, and the continuation law gives completeness. -/
noncomputable section
namespace Stability.Pulses
open Plane Set Filter Rows

/-- Partial and full turn estimates on one finite interval. -/
structure TurnControl (G : ℝ → ℝ → ℝ) (x θ : ℝ → ℝ) (a b C μ δ : ℝ) : Prop where
  continuous : ContinuousOn θ (Icc a b)
  mono : MonotoneOn θ (Icc a b)
  short : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → θ t ≤ θ s + 1 → x t - x s ≤ δ
  full : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ j : ℤ, θ s = j → θ t = θ s + 1 →
    ∃ φ : ℝ, |x t - x s - μ * (C * G (x s) φ)| ≤ μ / 2

variable {G : ℝ → ℝ → ℝ} {x θ : ℝ → ℝ} {a b C μ δ R : ℝ}

/-- A finite angular interval contains at most two incomplete turns.
Use the first integer above the starting angle, then take the integer
part of the remaining angular length. -/
theorem TurnControl.partition (h : TurnControl G x θ a b C μ δ)
    (hab : a ≤ b) (hd : 0 ≤ δ) {S : Set ℝ} (hr : MapsTo x (Icc a b) S) :
    ∃ (s φ : ℕ → ℝ) (m : ℕ), s 0 - x a ≤ δ ∧ x b - s m ≤ δ ∧
      ∀ i < m, s i ∈ S ∧ |s (i+1) - s i - μ * (C * G (s i) (φ i))| ≤ μ / 2 := by
  let j := ⌈θ a⌉
  have hj₁ : θ a ≤ (j:ℝ) := Int.le_ceil _
  have hj₂ : (j:ℝ) < θ a + 1 := Int.ceil_lt_add_one _
  by_cases hh : θ b ≤ j
  · refine ⟨fun _ => x a,0,0,by simpa using hd,?_,by simp⟩
    exact h.short _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab) hab
      (hh.trans hj₂.le)
  let m := ⌊θ b - j⌋₊
  have hm : (m:ℝ) ≤ θ b - j := Nat.floor_le (by linarith)
  have hm' : θ b - j < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hex (i : ℕ) : ∃ t, i ≤ m → t ∈ Icc a b ∧ θ t = (j:ℝ) + i := by
    by_cases hi : i ≤ m
    · have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hab h.continuous
        (show (j:ℝ) + i ∈ Icc (θ a) (θ b) from ⟨by linarith,by linarith⟩)
      exact ⟨t,fun _ => ⟨ht,ht'⟩⟩
    exact ⟨a,fun h => (hi h).elim⟩
  choose t ht using hex
  have hf (i : ℕ) : ∃ φ : ℝ, i < m →
      |x (t (i+1)) - x (t i) - μ * (C * G (x (t i)) φ)| ≤ μ / 2 := by
    by_cases hi : i < m
    · obtain ⟨hl,hel⟩ := ht i hi.le
      obtain ⟨hu,heu⟩ := ht (i+1) hi
      have hlt : t i ≤ t (i+1) := by
        by_contra! hbad
        have hle := h.mono hu hl hbad.le
        rw [hel,heu,Nat.cast_succ] at hle
        linarith
      obtain ⟨φ,hφ⟩ := h.full _ hl _ hu hlt (j+i) (by push_cast; exact hel)
        (by rw [hel,heu,Nat.cast_succ]; ring)
      exact ⟨φ,fun _ => hφ⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose φ hφ using hf
  obtain ⟨h₀,h₀'⟩ := ht 0 (Nat.zero_le _)
  obtain ⟨h₁,h₁'⟩ := ht m le_rfl
  exact ⟨x ∘ t,φ,m,h.short _ (left_mem_Icc.mpr hab) _ h₀ h₀.1 (by simpa [h₀'] using hj₂.le),
    h.short _ h₁ _ (right_mem_Icc.mpr hab) h₁.2 (by linarith),
    fun i hi => ⟨hr (ht i hi.le).1,hφ i hi⟩⟩

theorem TurnControl.along (h : TurnControl G x θ a b C μ (R/4))
    (hab : a ≤ b) (hR : 0 ≤ R) (hr : MapsTo x (Icc a b) (Icc R 1)) :
    Along G C μ R (x a) (x b) :=
  h.partition hab (by positivity) hr

theorem high_score {ι : Type} [Fintype ι] (i : ι) (p : (ι → ℝ) → ℝ)
    (D : ℕ) (w : ι → ℝ) {T r : ℝ} (hT : 1 ≤ T) (hr : 1 ≤ r) :
    score i p D T r w ≤ -1 := by
  have h₁ : 1 ≤ (1 + w i ^ 2) * r :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (w i)]) hr
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁)
    (by positivity : 0 ≤ size w ^ 4)
  have he : 0 ≤ error p w := add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one _))
  unfold score
  nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ T) D) he]


/-- On a passage above one the negative score absorbs the return error
on every full turn, regardless of whether any row is infinite. -/
theorem TurnControl.high_bound (h : TurnControl G x θ a b C μ (1/4))
    (hab : a ≤ b) (hC : 1 ≤ C) (hμ : 0 < μ)
    (hR : 1 ≤ R) (hr : MapsTo x (Icc a b) (Icc R (R+1)))
    (hg : ∀ z, 1 ≤ z → ∀ φ, G z φ ≤ -1) :
    x b - x a ≤ 1/2 := by
  obtain ⟨s,φ,m,h₀,h₁,hstep⟩ := h.partition hab (by norm_num) hr
  apply Decomposition.bound
  refine ⟨s,m,h₀,h₁,fun i hi => ?_⟩
  obtain ⟨hz,he⟩ := hstep i hi
  have hneg : C * G (s i) (φ i) ≤ -1 := by
    linarith [mul_le_mul_of_nonneg_left (hg _ (hR.trans hz.1) (φ i))
      (by linarith : 0 ≤ C)]
  linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hneg hμ.le]

/-- Translate the last passage argument to a radial strip of width one. -/
theorem unit_passage {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn x (Icc 0 t))
    (hx : x 0 < R) (hy : R+1 ≤ x t) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ t ∧ x a = R ∧ x b = R+1 ∧
      MapsTo x (Icc a b) (Icc R (R+1)) := by
  obtain ⟨a,b,ha,hab,hb,h₁,h₂,hr⟩ := last_passage (x := fun s => x s - R + 1) ht
    zero_lt_one ((hc.sub continuousOn_const).add continuousOn_const)
    (by linarith) (by linarith)
  have hne : a ≠ b := by intro h; rw [h] at h₁; linarith
  refine ⟨a,b,ha,hab.lt_of_ne hne,hb,by linarith,by linarith,?_⟩
  intro s hs
  obtain ⟨hl,hu⟩ := hr hs
  exact ⟨by linarith,by linarith⟩

/-- A cleared radial derivative. The three coefficients include χ.
Their bound K is uniform on a compact range of clock parameters. -/
def Damped (P : ℕ) (T K : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  ∃ A B C D : ℝ, |A| ≤ K ∧ |B| ≤ K ∧ |C| ≤ K ∧ 0 ≤ D ∧
    HasDerivAt x (D * ((A + B * x t + C * x t ^ 2) -
      (T^P)⁻¹ * (1 + x t)^3)) t

theorem Damped.nonpositive {P : ℕ} {T K W t : ℝ}
    (h : Damped P T K x t) (hT : 0 < T) (hW : T ≤ W) (hK : 0 ≤ K)
    (hx : K * W^P ≤ x t) : ∃ v : ℝ, HasDerivAt x v t ∧ v ≤ 0 := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,hd⟩ := h
  have hW' := hT.trans_le hW
  have hpos : 0 ≤ x t := (by positivity : 0 ≤ K * W^P).trans hx
  refine ⟨_,hd,mul_nonpos_of_nonneg_of_nonpos hD (sub_nonpos.mpr ?_)⟩
  calc
    _ ≤ K * (1 + x t)^2 := by
      linarith [(le_abs_self _).trans hA,
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hB) hpos,
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC) (sq_nonneg (x t)),
        mul_nonneg hK hpos]
    _ ≤ _ := by
      rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hW P) hK
      have hbound := (hpow.trans hx).trans (le_add_of_nonneg_left zero_le_one)
      linarith [mul_le_mul_of_nonneg_right hbound (sq_nonneg (1+x t))]

/-- Cubic damping prevents an upward crossing of the high strip when
the clock parameter lies below W. -/
theorem damping_barrier {P : ℕ} {T K W t : ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn x (Icc 0 t)) (hx : x 0 < R)
    (hT : 0 < T) (hW : T ≤ W) (hK : 0 ≤ K) (hR : K * W^P ≤ R)
    (hd : ∀ s ∈ Ioo 0 t, R ≤ x s → Damped P T K x s) : x t < R+1 := by
  by_contra! hy
  obtain ⟨a,b,ha,hab,hb,h₁,h₂,hr⟩ := unit_passage ht hc hx hy
  have hv (s : ℝ) (hs : s ∈ Ioo a b) :=
    (hd s ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩ (hr (Ioo_subset_Icc_self hs)).1).nonpositive
      hT hW hK (hR.trans (hr (Ioo_subset_Icc_self hs)).1)
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope x hab (hc.mono (Icc_subset_Icc ha hb))
    (fun s hs => (hv s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨v,hv',hle⟩ := hv s hs
  rw [hv'.deriv,eq_div_iff (sub_pos.mpr hab).ne'] at he
  linarith [mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr hab.le)]


variable {E : Type} [NormedAddCommGroup E]

/-- Finite-interval hypotheses for the cleared field. Put T = 0 on the
stationary planes. In the compact parameter range only the three
coefficients of χU require a common bound, while the positive
denominator-clearing factor may vary without any such bound. -/
structure BoundedData (f : Evolution E) (X T : E → ℝ) (P : ℕ)
    (G : ℝ → ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous X
  initial : ∀ u, X u ≤ 2 * ‖u‖^2
  bound : ∀ u t, 0 ≤ t → f.live u t → ‖f.run u t‖^2 ≤ 2 * ‖u‖^2 + X (f.run u t)
  stationary : ∀ u, T u ≤ 0 → ∀ t, 0 ≤ t → f.live u t → f.run u t = u
  turns : ∀ R : ℝ, 2 ≤ R → ∀ᶠ W : ℝ in atTop, ∀ u, T u = W →
    ∀ a b, 0 ≤ a → a ≤ b → f.live u b →
      MapsTo (X ∘ f.run u) (Icc a b) (Icc R (R+1)) →
      ∃ θ C μ, 1 ≤ C ∧ 0 < μ ∧ TurnControl (G W) (X ∘ f.run u) θ a b C μ (1/4)
  compact : ∀ S W : ℝ, 0 ≤ S → 1 ≤ W → ∃ K : ℝ, 0 ≤ K ∧
    ∀ u, ‖u‖ ≤ S → T u ∈ Ioc 0 W →
      ∀ s, 0 < s → f.live u s → 1 ≤ X (f.run u s) →
        Damped P (T u) K (X ∘ f.run u) s

namespace BoundedData

variable {f : Evolution E} {X T : E → ℝ} {P : ℕ} {g : ℝ → ℝ → ℝ → ℝ}
  (h : BoundedData f X T P g)
include h

theorem radial_bound (hg : ∀ W, 1 ≤ W → ∀ z, 1 ≤ z → ∀ φ, g W z φ ≤ -1)
    (S : ℝ) (hS : 0 ≤ S) :
    ∃ B : ℝ, ∀ u, ‖u‖ ≤ S → ∀ t, 0 ≤ t → f.live u t → X (f.run u t) ≤ B := by
  let R := 2 * S^2 + 2
  have hR : 2 ≤ R := by unfold R; nlinarith [sq_nonneg S]
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (h.turns R hR))
  have hW' := (hW W le_rfl).1
  obtain ⟨K,hK,hK'⟩ := h.compact S W hS hW'
  let M := max R (K * W^P)
  have hm : R ≤ M := le_max_left _ _
  refine ⟨M+1,fun u hu t ht hl => ?_⟩
  have hi : X u < R := by
    unfold R
    linarith [h.initial u,pow_le_pow_left₀ (norm_nonneg _) hu 2]
  by_cases hn : T u ≤ 0
  · rw [h.stationary u hn t ht hl]
    linarith
  have hc := h.continuous.comp_continuousOn (Evolution.continuous_run hl)
  have hx : (X ∘ f.run u) 0 < R := by simpa [f.start] using hi
  rcases le_total (T u) W with hlow|hhigh
  · refine (damping_barrier ht hc (hx.trans_le hm) (lt_of_not_ge hn)
      hlow hK (le_max_right R (K*W^P)) ?_).le
    intro s hs hs'
    exact hK' u hu ⟨lt_of_not_ge hn,hlow⟩ s hs.1
      (Evolution.live_mono hl ⟨hs.1.le,hs.2.le⟩)
      ((show 1 ≤ M by linarith).trans hs')
  have hh := hW (T u) hhigh
  suffices hfinal : (X ∘ f.run u) t < R+1 from
    hfinal.le.trans (add_le_add_left hm _)
  by_contra! hy
  obtain ⟨a,b,ha,hab,hb,h₁,h₂,hr⟩ := unit_passage ht hc hx hy
  obtain ⟨θ,C,μ,hC,hμ,hturn⟩ := hh.2 u rfl a b ha hab.le
    (Evolution.live_mono hl ⟨ha.trans hab.le,hb⟩) hr
  have hgain := hturn.high_bound hab.le hC hμ (by linarith : 1 ≤ R) hr (hg _ hh.1)
  linarith

/-- A bound on a finite interval gives the same bound for the entire
forward orbit, uniformly over a ball of starts. -/
theorem forward_bound (hg : ∀ W, 1 ≤ W → ∀ z, 1 ≤ z → ∀ φ, g W z φ ≤ -1)
    (S : ℝ) (hS : 0 ≤ S) :
    ∃ B : ℝ, ∀ u, ‖u‖ ≤ S → ∀ t, 0 ≤ t → f.live u t ∧ ‖f.run u t‖ ≤ B := by
  obtain ⟨R,hr⟩ := h.radial_bound hg S hS
  refine ⟨Real.sqrt (2*S^2+R),fun u hu => ?_⟩
  have bound (t : ℝ) (ht : 0 ≤ t) (hl : f.live u t) :
      ‖f.run u t‖ ≤ Real.sqrt (2*S^2+R) := by
    apply Real.le_sqrt_of_sq_le
    linarith [h.bound u t ht hl,hr u hu t ht hl,pow_le_pow_left₀ (norm_nonneg _) hu 2]
  intro t ht
  have hl := f.continuation u _ bound t ht
  exact ⟨hl,bound t ht hl⟩



end BoundedData

/-- The conclusion of Lemma 3.5 under the two regimes of finite-time
estimates. The score is the actual row polynomial test. -/
theorem bounded_images [NormedSpace ℝ E] {F : E → E} {f : Evolution E}
    {X T : E → ℝ} {P m D e : ℕ} {p : MvPolynomial (Vars m) ℤ} {a : Axis m → ℕ}
    (hr : ODE.Realizes f F) (h : BoundedData f X T P (test p a D e)) :
    (∀ u, ODE.Solves F u (f.run u)) ∧
    ∀ S : Set E, Bornology.IsBounded S →
      Bornology.IsBounded {y : E | ∃ u ∈ S, ∃ γ, ODE.Solves F u γ ∧
        ∃ t : ℝ, 0 ≤ t ∧ γ t = y} := by
  have hg (W : ℝ) (hW : 1 ≤ W) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ) :
      test p a D e W z φ ≤ -1 :=
    high_score none (realValue p e) D (signal a W φ) hW hz
  constructor
  · intro u
    obtain ⟨_,hu⟩ := h.forward_bound hg ‖u‖ (norm_nonneg _)
    exact hr.solve u (fun t ht => (hu u le_rfl t ht).1)
  intro S hS
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hS
  obtain ⟨B,hB⟩ := h.forward_bound hg (max R 0) (le_max_right _ _)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨B,?_⟩
  rintro y ⟨u,hu,γ,hγ,t,ht,rfl⟩
  rw [← (hr.maximal u γ hγ t ht).2]
  exact (hB u ((hR u hu).trans (le_max_left _ _)) t ht).2

/-- Radial part of a complex equation with a scalar multiplier. -/
theorem radial_complex {w : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (h : HasDerivAt w (v * w t) t) :
    HasDerivAt (fun s => ‖w s‖^2) (2 * (v.re * ‖w t‖^2)) t := by
  convert h.norm_sq using 1
  rw [real_inner_eq_re_inner ℂ,← smul_eq_mul v (w t),inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [pow_two]

/-- The cleared scalar multiplier contributes D to radial speed while
the imaginary component makes no contribution. -/
theorem radial_cleared {w : ℝ → ℂ} {t T U V χ d : ℝ} {P : ℕ} (hw : w t ≠ 0)
    (h : HasDerivAt w (((d:ℂ) * (χ * (Complex.ofReal (U / (2 * ‖w t‖^2)) +
      Complex.I * V / 2) - Complex.ofReal ((T^P)⁻¹ * (1 + ‖w t‖^2)^3 / (2 * ‖w t‖^2)))) * w t) t) :
    HasDerivAt (fun s => ‖w s‖^2) (d * (χ * U - (T^P)⁻¹ * (1 + ‖w t‖^2)^3)) t := by
  convert radial_complex h using 1
  have hn := norm_ne_zero_iff.mpr hw
  rw [div_eq_mul_inv (Complex.I * V),show (2:ℂ)⁻¹ = ↑((2:ℝ)⁻¹) by simp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.sub_re,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]
  field_simp

theorem clock_constant {z : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn z (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ c : ℝ, HasDerivAt z (Complex.I * c * z s) s) :
    ‖z t‖^2 = ‖z 0‖^2 := by
  rcases ht.eq_or_lt with h | h
  · rw [h]
  have hv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s => ‖z s‖^2) 0 s := by
    obtain ⟨c,hc⟩ := hd s hs
    simpa using radial_complex hc
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun s => ‖z s‖^2) (fun _ => 0)
    h (hc.norm.pow 2) hv
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')

end Stability.Pulses
