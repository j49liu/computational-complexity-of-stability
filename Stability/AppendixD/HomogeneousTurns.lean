import Stability.AppendixD.Gain

/-! # The two alternatives for homogeneous turns in Proposition D.1

The positive scale h includes the leading harmonic coefficient.
The product h H is the size of the phase correction. Keeping the
first and second harmonics separate permits growth when H is small.
-/

noncomputable section
namespace Stability.Isolation.Passage
open Real Filter Topology

variable {h H a b u v : ℝ}

theorem cos_near (ha : Near a) : 3/5 ≤ cos (2*a) := by
  rw [Real.cos_two_mul]
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) (show 9/10 ≤ |cos a| from ha) 2
  rw [sq_abs] at hc
  linarith

theorem cos_mid (ha : |cos a| ≤ 1/4) : cos (2*a) ≤ -7/8 := by
  rw [Real.cos_two_mul]
  have hc := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hc
  linarith

structure HomTurn (h H a b u v : ℝ) : Prop where
  scale : 0 < h
  factor : 0 < H
  step : Step (h*H) a b
  upper : v - u ≤ -h*cos (2*a) + h/4

theorem HomTurn.charge (t : HomTurn h H a b u v) :
    v + (512/H) * level b ≤ u + (512/H) * level a - h/4 := by
  have hh := t.scale
  have hH := t.factor
  apply t.step.budget (by positivity)
  · intro ha
    nlinarith [t.upper,cos_near ha]
  intro _
  rw [show 512/H * (h*H/256) = 2*h by field_simp; ring]
  nlinarith [t.upper,neg_one_le_cos (2*a)]

theorem hom_segment {p y : ℕ → ℝ} {m : ℕ} (hH : 0 < H)
    (t : ∀ i < m, HomTurn h H (p i) (p (i+1)) (y i) (y (i+1))) :
    y m - y 0 ≤ 1024/H - m*(h/4) := by
  have h' := cumulative (y := y) (p := p) (m := m) (β := 512/H)
    (by positivity) (loss := h/4) (fun i hi => (t i hi).charge)
  rw [show (1024:ℝ)/H = 2*(512/H) by ring]
  exact h'

theorem hom_decay {p y : ℕ → ℝ}
    (t : ∀ i, HomTurn h H (p i) (p (i+1)) (y i) (y (i+1))) :
    Tendsto y atTop atBot := by
  have hH := (t 0).factor
  have hh := (t 0).scale
  exact decay (p := p) (β := 512/H) (by positivity)
    (loss := h/4) (by positivity) (fun i => (t i).charge)

theorem Step.displacement {l : ℝ} (t : Step l a b) : |b-a| ≤ 2*l := by
  have hl := t.positive
  have h := abs_le.mp t.error
  rw [abs_le]
  constructor <;> nlinarith [Real.neg_one_le_sin a,Real.sin_le_one a]

/-- Starting in the middle of a growing arc, the solution can gain
any prescribed logarithmic amount once the phase correction is small
enough. The final turn may end outside the arc. -/
theorem hom_excursion {p y : ℕ → ℝ} {L : ℝ} (hp : cos (p 0) = 0)
    (small : 16*L*H ≤ 1)
    (t : ∀ i, HomTurn h H (p i) (p (i+1)) (y i) (y (i+1)))
    (lower : ∀ i, -h*cos (2*p i) - h/4 ≤ y (i+1) - y i) :
    ∃ m, L ≤ y m - y 0 := by
  have hh := (t 0).scale
  have hH := (t 0).factor
  have hmove (i : ℕ) : |cos (p i)| ≤ i * (2*(h*H)) := by
    induction i with
    | zero => simp [hp]
    | succ i ih =>
      have h₁ := (abs_cos_sub_cos_le _ _).trans (t i).step.displacement
      rw [Nat.cast_succ]
      linarith [abs_sub_abs_le_abs_sub (cos (p (i+1))) (cos (p i))]
  by_contra! hb
  have hgain (i : ℕ) : i*(h/2) ≤ y i - y 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hl : (i:ℝ)*(h/2) < L := ih.trans_lt (hb i)
      have hc : |cos (p i)| ≤ 1/4 := by
        linarith [hmove i,mul_le_mul_of_nonneg_right hl.le hH.le]
      rw [Nat.cast_succ]
      nlinarith [lower i,cos_mid hc]
  obtain ⟨m,hm⟩ := exists_nat_gt (L/(h/2))
  exact ((hgain m).trans_lt (hb m)).not_ge ((div_lt_iff₀ (by positivity : 0 < h/2)).mp hm).le

end Stability.Isolation.Passage
