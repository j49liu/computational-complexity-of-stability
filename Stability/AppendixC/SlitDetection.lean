import Stability.AppendixC.SlitNeighborhood
import Stability.AppendixC.SlitLaurent

/-! # Reading off the coded set in Appendix C

For the interpolation pattern of Lemma C.2 the zeros of the contour
integral are exactly the missing indices, shifted and doubled. The
finite initial shift ensures that every zero gives a periodic orbit,
even when there are only finitely many zeros. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open scoped ComplexConjugate

variable {C : ℝ} {F : ℂ → ℂ} {W : ℕ → Prop} {h n : ℕ}

/-- The h initial positive integers in E are present unconditionally. -/
def Pattern (F : ℂ → ℂ) (W : ℕ → Prop) (h : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → (jump n (label n) F = 0 ↔ ∃ j : ℕ, n = 2*(h+1+j) ∧ ¬ W j)

theorem pattern_of_laurent (hf : Differentiable ℂ F)
    (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) {a : ℕ → ℂ}
    (ha : Summable (fun m => ‖a m‖))
    (he : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m => a m * z^m) (F z))
    (hl : ∀ n : ℕ, 0 < n → (laurent n (label n) a = 0 ↔
      ∃ j : ℕ, n = 2*(h+1+j) ∧ ¬ W j)) : Pattern F W h := by
  intro n hn
  exact (jump_zero_iff hn hf.continuous (fun z hz => hF z hz.le) ha he).trans (hl n hn)

theorem Pattern.tail (hw : Pattern F W h) :
    (∀ᶠ n : ℕ in atTop, jump n (label n) F ≠ 0) ↔ ∀ᶠ j in atTop, W j := by
  constructor
  · intro hj
    obtain ⟨N,hN⟩ := eventually_atTop.mp hj
    filter_upwards [eventually_ge_atTop N] with j hj
    by_contra he
    exact hN (2*(h+1+j)) (by omega) ((hw _ (by omega)).mpr ⟨j,rfl,he⟩)
  intro hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp hj
  filter_upwards [eventually_ge_atTop (2*(h+1+N))] with n hn
  intro he
  obtain ⟨j,hj,hj'⟩ := (hw n (by omega)).mp he
  exact hj' (hN j (by omega))

theorem Pattern.full (hw : Pattern F W h) :
    (∀ n : ℕ, 0 < n → jump n (label n) F ≠ 0) ↔ ∀ j, W j := by
  constructor
  · intro hj j
    by_contra he
    exact hj (2*(h+1+j)) (by omega) ((hw _ (by omega)).mpr ⟨j,rfl,he⟩)
  intro hj n hn he
  obtain ⟨j,_,hj'⟩ := (hw n hn).mp he
  exact hj' (hj j)

theorem small_enough (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hh : 5/(C-2) ≤ (h:ℝ)) (hn : 2*h < n) :
    Small n (label n) ∧ 2*(1+(10*label n)^2) < C*(1-label n) := by
  have hc₀ : 0 < C-2 := sub_pos.mpr hc
  have hn₀ : 2*(h:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have h₁ : 10/(C-2) < 1+(n:ℝ) := by
    rw [show 10/(C-2) = 2*(5/(C-2)) by ring]
    linarith
  have h₂ : label n < (C-2)/10 := by
    rw [label,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_lt_iff₀ hc₀).mp h₁]
  have h₃ : label n < 1/1000 := by linarith
  have h₄ : 0 < label n := by unfold label; positivity
  refine ⟨⟨Nat.cast_pos.mpr (by omega),rfl,h₃⟩,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hc' h₄.le]

theorem Pattern.missing_cycle (hw : Pattern F W h)
    (hc : 2 < C) (hc' : C ≤ 2+1/1000) (hh : 5/(C-2) ≤ (h:ℝ))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hn : 0 < n) (hj : jump n (label n) F = 0) :
    ∃ (X : Path) (d : ℝ), Physical C F X ∧ X.p 0 = n ∧ Cycle X d ∧
      ∀ t, 0 ≤ t → X.s t ∈ Icc (label n^4) (4*label n^4) := by
  obtain ⟨j,he,_⟩ := (hw n hn).mp hj
  obtain ⟨hs,hcost⟩ := small_enough hc hc' hh (n := n) (by omega)
  have hp : rotation n = 1 := by simpa using rotation_int (n:ℤ)
  exact periodic (Space.exists_aux (by linarith) hf) hs hp hf hF hj
    ⟨by linarith,hc'⟩ hcost

theorem Pattern.global_iff (hw : Pattern F W h)
    (hc : 2 < C) (hc' : C ≤ 2+1/1000) (hh : 5/(C-2) ≤ (h:ℝ))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) :
    (∀ X : Path, Physical C F X → Tendsto X.s atTop (𝓝 0)) ↔ ∀ j, W j := by
  rw [← hw.full]
  constructor
  · intro hd n hn hj
    obtain ⟨X,_,hX,_,_,hb⟩ := hw.missing_cycle hc hc' hh hf hF hn hj
    have ht : label n ^ 4 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (hd X hX)
      ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => (hb t ht).1))
    exact (not_le.mpr (by unfold label; positivity)) ht
  intro hj X hX
  refine hX.decay_of_aux hc hc' hf (fun A hA _ => ?_)
  by_contra he
  obtain ⟨n,hn,_,_,hz,_⟩ := hA.necessary ⟨by linarith,hc'⟩ hf hF hr he
  exact hj n hn hz

theorem Pattern.detection (hw : Pattern F W h)
    (hc : 2 < C) (hc' : C ≤ 2+1/1000) (hh : 5/(C-2) ≤ (h:ℝ))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) :
    (DecayNear C F ↔ ∀ᶠ j in atTop, W j) ∧
    (NoPeriodicNear C F ↔ ∀ᶠ j in atTop, W j) ∧
    ((∀ X : Path, Physical C F X → Tendsto X.s atTop (𝓝 0)) ↔ ∀ j, W j) := by
  obtain ⟨h₁,h₂⟩ := no_periodic_iff hc hc' hf hF hr
  exact ⟨h₂.symm.trans (h₁.trans hw.tail),h₁.trans hw.tail,hw.global_iff hc hc' hh hf hF hr⟩

theorem small_cycles_of_not_decay (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) (hne : ¬ DecayNear C F) :
    ∀ r : ℝ, 0 < r → ∃ (X : Path) (d : ℝ), Physical C F X ∧ Cycle X d ∧
      ∀ t, 0 ≤ t → X.s t < r := by
  intro r hr'
  by_contra h
  refine hne (decay_of_eventually_ne hc hc' hf hF hr ?_)
  filter_upwards [periodic_tail hc hc' hf hF hr'] with n hn
  intro hz
  obtain ⟨X,d,hX,_,hp,hb⟩ := hn hz
  exact h ⟨X,d,hX,hp,hb⟩

end Stability.Slit
