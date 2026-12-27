import Stability.Section05.PeriodConnection

/-! # The eight pieces of the circle-to-rectangle deformation

The paired pieces stay in a common closed quadrant and never pass
through the origin. This controls the straight-line deformation
including its moving vertices. -/
noncomputable section
namespace Stability.Period.Surface
open Set Real Pole
open scoped Matrix.Norms.Operator

def line (x y : Z) : Path where
  p := lerp x y
  v := fun _ => y-x
  hd := lerp_deriv x y
  hv := continuous_const

def vertex : ℕ → Z
  | 0 => (0,2)
  | 1 => (1,2)
  | 2 => (1,0)
  | 3 => (1,-2)
  | 4 => (0,-2)
  | 5 => (-1,-2)
  | 6 => (-1,0)
  | 7 => (-1,2)
  | _ => (0,2)

def side (k : ℕ) := line (vertex k) (vertex (k+1))

def unit : Path where
  p t := (sin (2*π*t),cos (2*π*t))
  v t := (2*π*cos (2*π*t),-2*π*sin (2*π*t))
  hd t := by
    have h := (hasDerivAt_id' t).const_mul (2*π)
    convert! h.sin.prodMk h.cos using 1
    ext <;> simp <;> ring
  hv := by fun_prop

def part (P : Path) (k : ℕ) : Path where
  p t := P.p ((k+t)/8)
  v t := (8:ℝ)⁻¹ • P.v ((k+t)/8)
  hd t := by
    have hd := (P.hd _).scomp t (((hasDerivAt_id' t).const_add (k:ℝ)).div_const 8)
    rw [one_div] at hd
    exact hd
  hv := by have hv := P.hv; fun_prop

theorem part_join (k : ℕ) : (part unit k).p 1 = (part unit (k+1)).p 0 := by
  simp [part]

theorem side_join (k : ℕ) : (side k).p 1 = (side (k+1)).p 0 := by
  simp [side,line,lerp]

theorem part_end : (part unit 7).p 1 = (part unit 0).p 0 := by
  norm_num [part,unit,show (7+1:ℝ)/8 = 1 by norm_num]

theorem side_end : (side 7).p 1 = (side 0).p 0 := by
  simp [side,line,lerp,vertex]

theorem quadrant {x y : Z} (hx : x.1^2 + x.2^2 = 1) (hy : y ≠ 0)
    (h₁ : 0 ≤ x.1*y.1) (h₂ : 0 ≤ x.2*y.2) {s : ℝ} (hs : s ∈ Picard.I) :
    lerp x y s ≠ 0 := by
  rcases hs.2.eq_or_lt with rfl|h
  · simpa [lerp] using hy
  intro he
  have ha : (1-s)*x.1+s*y.1 = 0 := congrArg Prod.fst he
  have hb : (1-s)*x.2+s*y.2 = 0 := congrArg Prod.snd he
  have hc : 1-s + s*(x.1*y.1+x.2*y.2) = 0 := by
    linear_combination x.1*ha + x.2*hb - (1-s)*hx
  linarith [mul_nonneg hs.1 (add_nonneg h₁ h₂)]

theorem unit_quadrants (a : ℝ) :
    (0 ≤ a → a ≤ π/2 → 0 ≤ sin a ∧ 0 ≤ cos a) ∧
    (π/2 ≤ a → a ≤ π → 0 ≤ sin a ∧ cos a ≤ 0) ∧
    (π ≤ a → a ≤ 3*π/2 → sin a ≤ 0 ∧ cos a ≤ 0) ∧
    (3*π/2 ≤ a → a ≤ 2*π → sin a ≤ 0 ∧ 0 ≤ cos a) := by
  have h := pi_pos
  refine ⟨fun p q => ⟨sin_nonneg_of_nonneg_of_le_pi p (by linarith),
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) q⟩,
    fun p q => ⟨sin_nonneg_of_nonneg_of_le_pi (by linarith) q,
      cos_nonpos_of_pi_div_two_le_of_le p (by linarith)⟩,?_,?_⟩
  · intro p q
    have hs := sin_nonneg_of_nonneg_of_le_pi (x := a-π) (by linarith) (by linarith)
    rw [sin_sub_pi] at hs
    exact ⟨by linarith,cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)⟩
  intro p q
  have hs := sin_nonneg_of_nonneg_of_le_pi (x := 2*π-a) (by linarith) (by linarith)
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2*π-a) (by linarith) (by linarith)
  rw [Real.sin_two_pi_sub] at hs
  rw [Real.cos_two_pi_sub] at hc
  exact ⟨by linarith,hc⟩

set_option maxHeartbeats 600000 in
theorem common_quadrant (k : ℕ) (hk : k < 8) {t : ℝ} (ht : t ∈ Picard.I) :
    let x := (part unit k).p t
    let y := (side k).p t
    y ≠ 0 ∧ 0 ≤ x.1 * y.1 ∧ 0 ≤ x.2 * y.2 := by
  have h₀ := mul_nonneg Real.pi_pos.le ht.1
  have h₁ := mul_le_of_le_one_right Real.pi_pos.le ht.2
  have hh := Real.pi_pos
  have hl := ht.1
  have hr := ht.2
  have h := unit_quadrants (2*π*(((k:ℝ)+t)/8))
  interval_cases k
  · obtain ⟨ha,hb⟩ := h.1 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.snd he
      norm_num [side,line,lerp,vertex] at h'
      linarith
    · apply mul_nonneg
      · exact ha
      · norm_num [side,line,lerp,vertex]; linarith
    · apply mul_nonneg
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.1 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.fst he
      norm_num [side,line,lerp,vertex] at h'
    · apply mul_nonneg
      · exact ha
      · norm_num [side,line,lerp,vertex]
    · apply mul_nonneg
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.2.1 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.fst he
      norm_num [side,line,lerp,vertex] at h'
    · apply mul_nonneg
      · exact ha
      · norm_num [side,line,lerp,vertex]
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.2.1 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.snd he
      norm_num [side,line,lerp,vertex] at h'
      linarith
    · apply mul_nonneg
      · exact ha
      · norm_num [side,line,lerp,vertex]; linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.2.2.1 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.snd he
      norm_num [side,line,lerp,vertex] at h'
      linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact ha
      · norm_num [side,line,lerp,vertex]; linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.2.2.1 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.fst he
      norm_num [side,line,lerp,vertex] at h'
      linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact ha
      · norm_num [side,line,lerp,vertex]
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.2.2.2 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.fst he
      norm_num [side,line,lerp,vertex] at h'
      linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact ha
      · norm_num [side,line,lerp,vertex]
    · apply mul_nonneg
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith
  · obtain ⟨ha,hb⟩ := h.2.2.2 (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h' := congrArg Prod.snd he
      norm_num [side,line,lerp,vertex] at h'
      linarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact ha
      · norm_num [side,line,lerp,vertex]; linarith
    · apply mul_nonneg
      · exact hb
      · norm_num [side,line,lerp,vertex]; linarith

theorem sector_safe (k : ℕ) (hk : k < 8) : Safe (part unit k) (side k) := by
  intro s hs t ht
  obtain ⟨hy,h₁,h₂⟩ := common_quadrant k hk ht
  exact quadrant (sin_sq_add_cos_sq _) hy h₁ h₂ hs

end Stability.Period.Surface
