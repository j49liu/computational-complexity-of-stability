import Stability.Section02.Tests
import Plane.FlowReverse

/-!
# From radial turn estimates to Lyapunov stability

Here X is the squared radius in the response coordinate. A section can
use a lifted phase even when the physical trajectory returns on the
opposite sign sheet. The hypotheses below concern finite turns only.
-/
namespace Stability.Pulses

open Plane Set Filter Topology

/-- Extract a last passage from η to 2η. The upper endpoint is the
first hit of 2η. No assumption of monotonicity is needed. -/
theorem last_passage {x : ℝ → ℝ} {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (hc : ContinuousOn x (Icc 0 T)) (hi : x 0 < η) (hf : 2 * η ≤ x T) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ x a = η ∧ x b = 2 * η ∧
      MapsTo x (Icc a b) (Icc η (2 * η)) := by
  have compact (t y : ℝ) (ht : t ≤ T) : IsCompact (Icc 0 t ∩ x ⁻¹' {y}) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc_right ht)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b,⟨hb,hb'⟩,hfirst⟩ := (compact T (2 * η) le_rfl).exists_isLeast
    (intermediate_value_Icc hT hc (show 2 * η ∈ Icc (x 0) (x T) from ⟨by linarith,hf⟩)
      |>.imp fun _ h => ⟨h.1,h.2⟩)
  change x b = 2 * η at hb'
  have hc' := hc.mono (Icc_subset_Icc_right hb.2)
  obtain ⟨a,⟨ha,ha'⟩,hlast⟩ := (compact b η hb.2).exists_isGreatest
    (intermediate_value_Icc hb.1 hc' (show η ∈ Icc (x 0) (x b) from ⟨hi.le,by linarith⟩)
      |>.imp fun _ h => ⟨h.1,h.2⟩)
  change x a = η at ha'
  refine ⟨a,b,ha.1,ha.2,hb.2,ha',hb',fun t ht => ?_⟩
  have ht₀ := ha.1.trans ht.1
  constructor
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.2
      (hc'.mono (Icc_subset_Icc_left ht₀)) (show η ∈ Icc (x t) (x b) from ⟨h.le,by linarith⟩)
    have hst := hlast (show s ∈ Icc 0 b ∩ x ⁻¹' {η} from ⟨⟨ht₀.trans hs.1,hs.2⟩,hs'⟩)
    exact h.ne ((le_antisymm hs.1 (hst.trans ht.1)) ▸ hs')
  · by_contra! h
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht₀
      (hc'.mono (Icc_subset_Icc_right ht.2)) (show 2 * η ∈ Icc (x 0) (x t)
        from ⟨by linarith,h.le⟩)
    have hst := hfirst (show s ∈ Icc 0 T ∩ x ⁻¹' {2 * η} from
      ⟨⟨hs.1,hs.2.trans (ht.2.trans hb.2)⟩,hs'⟩)
    exact h.ne ((le_antisymm hs.2 (ht.2.trans hst)) ▸ hs'.symm)

/-- Two incomplete turns and any finite number of nonincreasing full
turns. If the passage occupies less than a turn, take m = 0. -/
def Decomposition (η x y : ℝ) : Prop :=
  ∃ (s : ℕ → ℝ) (m : ℕ), s 0 - x ≤ η / 4 ∧ y - s m ≤ η / 4 ∧
    ∀ i < m, s (i+1) ≤ s i

/-- Negative full-turn scores pay for the radial remainder. The
argument does not depend on the number of completed turns. -/
theorem Decomposition.of_return {η x y μ C : ℝ} (s φ : ℕ → ℝ) (m : ℕ)
    (G : ℝ → ℝ → ℝ) (hμ : 0 < μ) (hC : 1 ≤ C)
    (hs : s 0 - x ≤ η / 4) (he : y - s m ≤ η / 4)
    (hg : ∀ z ∈ Icc η 1, ∀ α, G z α ≤ -1)
    (hr : ∀ i < m, s i ∈ Icc η 1 ∧
      |s (i+1) - s i - μ * (C * G (s i) (φ i))| ≤ μ / 2) :
    Decomposition η x y := by
  refine ⟨s,m,hs,he,fun i hi => ?_⟩
  obtain ⟨hz,herr⟩ := hr i hi
  have hg' : C * G (s i) (φ i) ≤ -1 := by
    linarith [mul_le_mul_of_nonneg_left (hg _ hz (φ i)) (by linarith : 0 ≤ C)]
  linarith [(abs_le.mp herr).2,mul_le_mul_of_nonneg_left hg' hμ.le]

theorem Decomposition.bound {η x y : ℝ} (h : Decomposition η x y) : y - x ≤ η / 2 := by
  obtain ⟨s,m,hs,he,hf⟩ := h
  have hmono (i : ℕ) (hi : i ≤ m) : s i ≤ s 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hf i hi).trans (ih (by omega))
  linarith [hmono m le_rfl]

/-- R n t φ records the n-th completed turn and its phase. For the pulse
construction μ = T⁻ᴮ and ρ = T⁻ᴶ. The phase error per turn may be as
large as μρ/4. -/
def Outward (x : ℝ → ℝ) (γ μ ρ : ℝ) : Prop :=
  ∃ R : ℕ → ℝ → ℝ → Prop, R 0 0 0 ∧
    ∀ n t φ, n < ⌈3 / μ⌉₊ → R n t φ → 0 ≤ t → x t ∈ Ico (x 0) γ → |φ| ≤ ρ →
      ∃ s ψ, t < s ∧ R (n+1) s ψ ∧ x t + μ / 2 ≤ x s ∧ |ψ - φ| ≤ μ * ρ / 4

/-- Convert the signed score and the two error estimates on a turn
into the outward increment used in the finite induction. -/
theorem Outward.of_return {x : ℝ → ℝ} {γ μ ρ C : ℝ} (G : ℝ → ℝ → ℝ)
    (R : ℕ → ℝ → ℝ → Prop) (hx : 0 ≤ x 0) (hμ : 0 < μ) (hC : 1 ≤ C)
    (hg : ∀ z ∈ Icc 0 γ, ∀ α, |α| ≤ ρ → 1 ≤ G z α) (hstart : R 0 0 0)
    (hr : ∀ n t φ, n < ⌈3 / μ⌉₊ → R n t φ → 0 ≤ t → x t ∈ Ico (x 0) γ → |φ| ≤ ρ →
      ∃ s ψ, t < s ∧ R (n+1) s ψ ∧ |x s - x t - μ * (C * G (x t) φ)| ≤ μ / 2 ∧
        |ψ - φ| ≤ μ * ρ / 4) :
    Outward x γ μ ρ := by
  refine ⟨R,hstart,fun n t φ hn hR ht hz hφ => ?_⟩
  obtain ⟨s,ψ,hs,hR',herr,hψ⟩ := hr n t φ hn hR ht hz hφ
  refine ⟨s,ψ,hs,hR',?_,hψ⟩
  have hg' : 1 ≤ C * G (x t) φ :=
    one_le_mul_of_one_le_of_one_le hC (hg _ ⟨hx.trans hz.1,hz.2.le⟩ φ hφ)
  linarith [(abs_le.mp herr).1,mul_le_mul_of_nonneg_left hg' hμ.le]

/-- The induction needs at most ⌈3 / μ⌉ turns. It bounds the accumulated
phase error and keeps the section radii above the initial one. -/
theorem finite_gain {x : ℝ → ℝ} {γ μ ρ : ℝ}
    (hx : 0 ≤ x 0) (hγ : γ ≤ 1) (hμ : μ ∈ Ioc 0 1) (hρ : 0 < ρ)
    (h : Outward x γ μ ρ) :
    ∃ t : ℝ, 0 ≤ t ∧ γ ≤ x t := by
  obtain ⟨R,hstart,hstep⟩ := h
  let N := ⌈3 / μ⌉₊
  have hpos := hμ.1
  have hlow : 3 ≤ (N : ℝ) * μ := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hhigh : (N : ℝ) * μ ≤ 4 := by
    have hlt : (N : ℝ) - 1 < 3 / μ :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    linarith [(lt_div_iff₀ hpos).mp hlt,hμ.2]
  by_contra! hno
  have hind (i : ℕ) (hi : i ≤ N) : ∃ t φ, R i t φ ∧ 0 ≤ t ∧
      x 0 + i * μ / 2 ≤ x t ∧ |φ| ≤ i * μ * ρ / 4 := by
    induction i with
    | zero => exact ⟨0,0,hstart,le_rfl,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨t,φ,hr,ht,hx',hφ⟩ := ih (by omega)
      have hi' : (i : ℝ) * μ ≤ 4 := le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ N)) hpos.le) hhigh
      have hφ' : |φ| ≤ ρ := by linarith [mul_le_mul_of_nonneg_right hi' hρ.le]
      have hl : x 0 ≤ x t := (le_add_of_nonneg_right (by positivity)).trans hx'
      obtain ⟨s,ψ,hs,hr',hx'',hψ⟩ := hstep i t φ hi hr ht ⟨hl,hno t ht⟩ hφ'
      refine ⟨s,ψ,hr',ht.trans hs.le,?_,?_⟩
      · rw [Nat.cast_succ]
        linarith
      · rw [Nat.cast_succ]
        linarith [abs_sub_abs_le_abs_sub ψ φ]
  obtain ⟨t,_,_,ht,hx',_⟩ := hind N le_rfl
  linarith [hno t ht]

variable {E : Type} [NormedAddCommGroup E] {f : Evolution E} {X : E → ℝ} {e : ℕ}

/-- Terms depending on the frozen coordinates and the clock radius are
bounded by twice the squared initial norm in product coordinates.
The estimate on a passage is required only as long as the solution exists. -/
structure Estimates (e : ℕ) (f : Evolution E) (X : E → ℝ) : Prop where
  continuous : Continuous X
  zero : X 0 = 0
  bound : ∀ u t, 0 ≤ t → f.live u t →
    ‖f.run u t‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + X (f.run u t)
  finite : FiniteRows e → ∀ η : ℝ, η ∈ Ioo 0 (1 / 4) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, ‖u‖ < δ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → f.live u b →
      MapsTo (X ∘ f.run u) (Icc a b) (Icc η (2 * η)) →
      Decomposition η (X (f.run u a)) (X (f.run u b))
  infinite : ¬ FiniteRows e → ∃ γ : ℝ, γ ∈ Ioc 0 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ (u : E) (μ ρ : ℝ), ‖u‖ < δ ∧ 0 ≤ X u ∧
      μ ∈ Ioc 0 1 ∧ 0 < ρ ∧
      ((∀ t, 0 ≤ t → f.live u t) → Outward (X ∘ f.run u) γ μ ρ)

namespace Estimates

variable (h : Estimates e f X)
include h

private theorem small {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, ‖u‖ < ε → X u < η := by
  obtain ⟨ε,hε,hs⟩ := Metric.continuousAt_iff.mp
    (h.continuous.continuousAt (x := 0)) η hη
  refine ⟨ε,hε,fun u hu => ?_⟩
  have h' := hs (show dist u 0 < ε by simpa using hu)
  exact (le_abs_self (X u)).trans_lt (by simpa [h.zero] using h')

theorem stable (hf : FiniteRows e) : f.LS := by
  intro ε he
  let η := min (1 / 8) (ε ^ 2 / 8)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨δ,hδ,hd⟩ := h.finite hf η ⟨hη,hη'⟩
  obtain ⟨r,hr,hr'⟩ := h.small hη
  refine ⟨min (min δ r) (ε / 2), by positivity, fun u hu => ?_⟩
  obtain ⟨⟨huδ,hur⟩,huε⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hu
  have hX : X (f.run u 0) < η := by rw [f.start]; exact hr' u hur
  have hnorm (t : ℝ) (ht : 0 ≤ t) (hl : f.live u t) : ‖f.run u t‖ < ε := by
    have hb : X (f.run u t) < 2 * η := by
      by_contra! hbad
      obtain ⟨a,b,ha,hab,hbt,hstart,hend,hrange⟩ :=
        last_passage ht hη (h.continuous.comp_continuousOn (Evolution.continuous_run hl)) hX hbad
      have hdec := hd u huδ a b ha hab (Evolution.live_mono hl ⟨ha.trans hab,hbt⟩) hrange
      have hgain := hdec.bound
      simp only [Function.comp_apply] at hstart hend
      linarith
    have hsmall : ‖u‖ ^ 2 ≤ (ε / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) huε.le 2
    have hx : ‖f.run u t‖ ^ 2 < ε ^ 2 := by
      linarith [h.bound u t ht hl, (show η ≤ ε ^ 2 / 8 from min_le_right _ _)]
    exact lt_of_pow_lt_pow_left₀ 2 he.le hx
  intro t ht
  have hl := f.continuation u ε (fun s hs hs' => (hnorm s hs hs').le) t ht
  exact ⟨hl,hnorm t ht hl⟩

theorem unstable (hi : ¬ FiniteRows e) : ¬ f.LS := by
  intro hs
  obtain ⟨γ,hγ,hout⟩ := h.infinite hi
  obtain ⟨ε,he,hsmall⟩ := h.small hγ.1
  obtain ⟨δ,hδ,hstay⟩ := hs ε he
  obtain ⟨u,μ,ρ,hu,hx,hμ,hρ,hstep⟩ := hout δ hδ
  have hrun := hstep (fun t ht => (hstay u hu t ht).1)
  obtain ⟨t,ht,hreach⟩ := finite_gain (by simpa [f.start] using hx) hγ.2 hμ hρ hrun
  exact hreach.not_gt (hsmall _ (hstay u hu t ht).2)

theorem ls_iff [NormedSpace ℝ E] {F : E → E} (hr : ODE.Realizes f F) :
    ODE.LS F ↔ FiniteRows e := by
  rw [← hr.ls]
  exact ⟨fun hs => by_contra fun hi => h.unstable hi hs,h.stable⟩

end Estimates

open Rates

/-- The remaining input for the polynomial lower bound is a computable
list construction at the required degree together with the turn estimates
on its maximal flow. -/
theorem polynomial_hard {n d : ℕ} {g : ℕ → ℕ} (hg : Computable g)
    (hd : ∀ i, Poly.Domain n d (g i))
    (ht : ∀ i, ∃ f X, ODE.Realizes f (Poly.field n (g i)) ∧ Estimates i f X) :
    Hard PiThree (Poly.Domain n d) (fun i => ODE.LS (Poly.field n i)) := by
  intro Q hQ
  obtain ⟨a,ha,h⟩ := finiteRows_complete.2 Q hQ
  refine ⟨g ∘ a,hg.comp ha,fun i => ⟨hd _,?_⟩⟩
  obtain ⟨_,_,hr,hest⟩ := ht (a i)
  exact (h i).trans (hest.ls_iff hr).symm

end Stability.Pulses
