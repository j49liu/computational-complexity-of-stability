import Stability.AppendixD.HomogeneousTurns

/-! # General polynomial turns in Proposition D.1

The phase step has size h. In the radial equation τ is the extra
small power of s. The damping coefficient C includes the reciprocal
of the phase normalization. The error bound below is weakened from
order four to order one in s.
-/

noncomputable section
namespace Stability.Isolation.Passage
open Real Set

structure Turn (h τ C s G a b u v : ℝ) : Prop where
  phase : Step h a b
  scale : 0 < τ
  damping : 1 ≤ C
  parameter : 0 < s
  radius : 0 < u
  increment : ∃ V err : ℝ, |V| ≤ 2 ∧ (Near a → 1/2 ≤ V) ∧ |err| ≤ s ∧
    log v - log u = h*τ*(u*G*V - C*(u^2+s) + err)

variable {h τ C s G a b u v η M γ : ℝ}

theorem Turn.bounded (t : Turn h τ C s G a b u v) (hk : τ*|G| ≤ M) :
    log v - log u ≤ h*(2*u*M) := by
  obtain ⟨V,err,hv,_,he,eq⟩ := t.increment
  have hs := t.parameter
  have ht := t.scale
  have hu := t.radius
  have hg : G*V ≤ |G| * 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hl : 0 ≤ C*(u^2+s) - err := by
    nlinarith [t.damping,(abs_le.mp he).2,sq_nonneg u]
  rw [eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.phase.positive.le
  linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ τ*u),
    mul_le_mul_of_nonneg_left hk hu.le,mul_nonneg ht.le hl]

theorem Turn.contract (t : Turn h τ C s G a b u v) (ha : Near a)
    (hg : G ≤ u/2) : log v ≤ log u := by
  obtain ⟨V,err,hv,hV,he,eq⟩ := t.increment
  have hs := t.parameter
  have ht := t.scale
  have hu := t.radius
  have hh := t.phase.positive
  have hg' : G * V ≤ u := by
    nlinarith [mul_le_mul_of_nonneg_right hg (by linarith [hV ha] : 0 ≤ V),(abs_le.mp hv).2]
  rw [← sub_nonpos,eq]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  nlinarith [t.damping,(abs_le.mp he).2,sq_nonneg u,
    mul_le_mul_of_nonneg_left hg' hu.le]

/-- The same estimate treats a small crossing for stability and a
large crossing for bounded forward images. -/
theorem Turn.charge (t : Turn h τ C s G a b u v) (hu : u ∈ Icc η (2*η))
    (hg : G ≤ η/2) (hk : τ*|G| ≤ M) :
    log v + (1024*η*M) * level b ≤ log u + (1024*η*M) * level a := by
  have ht := t.scale
  have hM : 0 ≤ M := (by positivity : 0 ≤ τ*|G|).trans hk
  have hη : 0 < η := by linarith [hu.2,t.radius]
  have hh := t.phase.positive
  rw [← sub_zero (log u + _)]
  apply t.phase.budget (by positivity)
  · intro ha
    linarith [t.contract ha (by linarith [hu.1])]
  intro _
  linarith [t.bounded hk,mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ h*M)]

theorem Turn.grow (t : Turn h τ C s G a b u v) (ha : cos a ≤ -9/10)
    (hu : u ∈ Icc (√s) η) (hg : 2*γ ≤ G) (hg' : 0 < γ)
    (hk : C*η ≤ γ/4) (hs : (C+1)*√s ≤ γ/4) :
    cos b ≤ -9/10 ∧ h*τ*(γ/2*√s) ≤ log v - log u := by
  refine ⟨t.phase.trap ha,?_⟩
  have hn : Near a := le_abs.mpr (Or.inr (by linarith))
  obtain ⟨V,err,_,hV,he,eq⟩ := t.increment
  have h₁ := t.radius
  have h₂ := t.phase.positive
  have h₃ := t.scale
  have h₄ := t.damping
  have h₅ := t.parameter
  have hgv : γ ≤ G*V := by nlinarith [hV hn]
  have hc : C*u ≤ γ/4 := by nlinarith [hu.2]
  have hq : (C+1)*s ≤ γ/4*u := by
    have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg s)
    rw [mul_assoc,Real.mul_self_sqrt h₅.le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hu.1 (by positivity))
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hgv h₁.le,mul_le_mul_of_nonneg_right hc h₁.le,
    mul_le_mul_of_nonneg_left hu.1 hg'.le,(abs_le.mp he).1]

end Stability.Isolation.Passage
