import Stability.Section07.Control
import Stability.Section07.Epoch

/-! From the inspection readings between full turns of the lifted
argument to the radius estimates. The geometric input describes
individual crossings and the decoded run. None of the radius estimates
between crossings is required in that input. -/
noncomputable section
namespace Stability.Radial
attribute [local instance] Machine.top Machine.compact Machine.hausdorff
open Plane Pad Power Euler Filter Topology Real Set PortWalk Rates.Universal

/-- The angle variable is already multiplied by λ, so w = 2πλ. -/
structure Frame (e : ℕ) (K : ℝ) where
  δ : ℝ
  w : ℝ
  R : ℝ
  a : ℝ
  T : ℕ → ℕ
  inc : StrictMono T
  positive : 0 < δ
  small : δ < 1/100
  turn : 0 < w
  short : w < δ/100
  large : 1000 < R
  margin : exp (6*w) * sqrt ((1+δ)/(1-δ)) < K
  near₁ : Angle.scale 1 R e ≤ 1.01 * a
  near₂ : a ≤ 1.01 * Angle.scale 1 R e

namespace Frame
variable {e n : ℕ} {K : ℝ} (B : Frame e K)

theorem width : exp (4*B.w) ≤ 100 := by
  have he : 4*B.w ≤ 1 := by linarith [B.small,B.short]
  exact (exp_le_exp.mpr he).trans (by linarith [exp_one_lt_three])

def S : Scales :=
  Angle.scales e B.inc zero_lt_one B.large B.positive B.small (exp_pos _) B.width

def H := exp (6*B.w)

theorem H_pos : 0 < B.H := exp_pos _

theorem H_one : 1 ≤ B.H := one_le_exp_iff.mpr (by linarith [B.turn])

include B in
theorem K_pos : 0 < K :=
  lt_of_le_of_lt (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) B.margin

theorem cost : B.H * B.S.b * B.H ≤ K^2 * B.S.a := by
  have hp : 0 < 1-B.δ := by linarith [B.small]
  have hh := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) B.margin.le 2
  rw [mul_pow,sq_sqrt (div_nonneg (by linarith [B.positive]) hp.le),← mul_div_assoc,
    div_le_iff₀ hp] at hh
  change B.H * (1+B.δ) * B.H ≤ K^2 * (1-B.δ)
  unfold H
  linarith

theorem H_le : B.H ≤ K^2 := by
  have hv : B.S.a ≤ B.H * B.S.b := by
    apply le_trans _ (le_mul_of_one_le_left B.S.upper.le B.H_one)
    change 1-B.δ ≤ 1+B.δ
    linarith [B.positive]
  have hb := mul_le_mul_of_nonneg_right hv B.H_pos.le
  exact le_of_mul_le_mul_right (by linarith [B.cost] : B.H*B.S.a ≤ K^2*B.S.a) B.S.lower

/-- Raw readings d₁ and d₂ at the A and B sections. The static test
is used first because the length parameter depends on that input. -/
def Reading (i : ℕ) (s : ℝ) : Prop :=
  ∃ (j : ℕ) (d₁ d₂ : ℝ),
    |d₁ / Angle.scale 1 B.R j - 1| < B.δ/40 ∧ 1/2 < d₁/B.a ∧ d₁/B.a < 2 ∧
    (j = e → |d₂ / Angle.scale 1 B.R (j + B.T i) - 1| < B.δ/40) ∧
    0 < d₂ ∧ |s/d₂ - 1| < 3*B.δ/4

theorem mark {i : ℕ} {s : ℝ} (h : B.Reading i s) : Mark B.S i s := by
  obtain ⟨j,d₁,d₂,hd₁,h₁,h₂,hd₂,hd,hs⟩ := h
  have he := Angle.static_test zero_lt_one B.large B.small B.near₁ B.near₂ hd₁ h₁ h₂
  exact (Angle.mark_of_tests B.inc zero_lt_one B.large B.positive B.small (exp_pos _) B.width
    B.near₁ B.near₂ hd₁ (hd₂ he) h₁ h₂ hd hs).2

/-- A complete turn starting at the (i+1)st cut contains an inspection
before the next cut. No monotonicity is imposed between cuts. -/
def Hit (u : ℝ → Space n) (φ : ℝ → ℝ) (i : ℕ) (t : ℝ) (j : ℕ) :=
  0 ≤ t ∧ (i+1:ℝ)*B.w ≤ φ t ∧ φ t ≤ (i+2:ℝ)*B.w ∧
  B.Reading j (radius (u t)^2) ∧
    ∀ s, 0 ≤ s → (i+2:ℝ)*B.w ≤ φ s → t ≤ s

def Crossings (u : ℝ → Space n) (φ : ℝ → ℝ) :=
  ∃ (t : ℕ → ℝ) (j : ℕ → ℕ),
    (∀ i : ℕ, (∃ s, 0 ≤ s ∧ (i+2:ℝ)*B.w ≤ φ s) → B.Hit u φ i (t i) (j i)) ∧
    ((∀ i : ℕ, ∃ s, 0 ≤ s ∧ (i+2:ℝ)*B.w ≤ φ s) →
      ∀ l, (∀ᶠ i in atTop, j i = l) → ¬ U e l)

variable {F : Space n → Space n} {A : Law F} {x : Space n}
    {u : ℝ → Space n} {φ : ℝ → ℝ} {B : Frame e K}

theorem step (h : A.Angle x u φ) {i j k : ℕ} {s t : ℝ}
    (hs : B.Hit u φ i s j) (ht : B.Hit u φ (i+1) t k) :
    radius (u t)^2 ≤ B.S.M * radius (u s)^2 := by
  have h₁ := ht.2.1
  have h₂ := ht.2.2.1
  push_cast at h₁ h₂
  have ho := hs.2.2.2.2 t ht.1 (by linarith)
  change _ ≤ exp (4*B.w) * _
  rw [show 4*B.w = 2*(2*B.w) by ring]
  exact h.gain hs.1 ho (by linarith [hs.2.1])

theorem segment (h : A.Angle x u φ) (hz : 0 ≤ φ 0) (hc : B.Crossings u φ)
    {t : ℝ} (ht : 0 ≤ t) : Segment B.S B.H (radius (u 0)^2) (radius (u t)^2) := by
  have hw := B.turn
  have first {a : ℝ} (ha : 0 ≤ a) (hb : φ a ≤ 3*B.w) :
      radius (u a)^2 ≤ B.H * radius (u 0)^2 := by
    rw [H,show 6*B.w = 2*(3*B.w) by ring]
    exact h.gain le_rfl ha (by linarith)
  by_cases hs : φ t ≤ 3*B.w
  · exact .inl (first ht hs)
  let m := ⌊φ t / B.w - 2⌋₊
  have h₀ : 0 ≤ φ t / B.w - 2 := sub_nonneg.mpr ((le_div_iff₀ hw).mpr (by linarith))
  have hm : (m+2:ℝ)*B.w ≤ φ t := (le_div_iff₀ hw).mp (by
    have : (m:ℝ) ≤ φ t / B.w - 2 := Nat.floor_le h₀
    linarith)
  have hn : φ t < (m+3:ℝ)*B.w := (div_lt_iff₀ hw).mp (by
    have : φ t / B.w - 2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith)
  obtain ⟨a,j,hj,_⟩ := hc
  have ha (i : ℕ) (hi : i ≤ m) : B.Hit u φ i (a i) (j i) := by
    have h' : (i:ℝ) ≤ m := by exact_mod_cast hi
    exact hj i ⟨t,ht,(mul_le_mul_of_nonneg_right (add_le_add_left h' _) hw.le).trans hm⟩
  have hlast := ha m le_rfl
  right
  refine ⟨fun i => radius (u (a i)) ^ 2,j,m,first (ha 0 (Nat.zero_le _)).1 ?_,?_,
    fun i hi => B.mark (ha i hi).2.2.2.1,fun i hi => step h (ha i hi.le) (ha _ hi)⟩
  · have := (ha 0 (Nat.zero_le _)).2.2.1
    norm_num at this
    linarith
  rw [H,show 6*B.w = 2*(3*B.w) by ring]
  exact h.gain hlast.1 (hlast.2.2.2.2 t ht hm) (by linarith [hlast.2.1])

theorem inspect (h : A.Angle x u φ) (hc : B.Crossings u φ)
    (M : ∀ i, Machine e i) {c : ℝ} (hp : 0 < c)
    (hb : ∀ s, 0 ≤ s → c ≤ radius (u s)) :
    Inspections B.S M (fun s => radius (u s)^2) := by
  obtain ⟨t,j,hj,hm⟩ := hc
  have ht (i : ℕ) := hj i (h.reaches hp hb _)
  refine ⟨t,j,fun i => (ht i).1,fun i => B.mark (ht i).2.2.2.1,
    fun i => step h (ht i) (ht (i+1)),fun l hl => ?_⟩
  have hm := (M l).detects.mpr (hm (fun _ => h.reaches hp hb _) l hl)
  obtain ⟨_,p,_,hs⟩ := ((M l).ports.infinite_iff_walk (M l).closed).mp hm
  exact ⟨p,hs⟩

end Frame
end Stability.Radial
