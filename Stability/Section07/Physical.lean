import Stability.Section07.Forward

/-! Differential consequences of the physical field. The parameter d
here is the exponent of the time change, one less than the odd radial
exponent in the paper. The tangent term T includes one factor of r.
The scalar β includes λ. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Real

variable {n : ℕ} {F : Space n → Space n}

structure Law (F : Space n → Space n) where
  J : ℕ
  k : ℕ
  d : ℕ
  γ : ℝ
  T : Space n → Space n
  β : Space n → ℝ
  χ : Space n → ℝ
  damping : 0 < γ
  order : 4*J ≤ k
  zero : F 0 = 0
  tangent : ∀ x, dot x (T x) = 0
  stationary : ∀ x, T x = 0 → β x = 0
  parity : ∀ x, radius x ≤ 1 →
    |χ x - 1| ≤ (radius x ^ 2) ^ (k - 4*J)/100
  bounded : ∀ x, |β x| ≤ γ/2 * max 1 ((radius x ^ 2)^(4*J))
  equation : ∀ x, x ≠ 0 →
    F x = radius x ^ d • (χ x • T x +
      (β x - γ*((radius x ^ 2)^(k-4*J) + (radius x ^ 2)^k)) • x)

/-- The projection of an ambient vector times the radius. -/
def project (x p : Space n) :=
  radius x • p - (dot x p / radius x) • x

theorem project_tangent (x p : Space n) : dot x (project x p) = 0 := by
  by_cases h : x = 0
  · simp [h,dot,coord]
  have hp := radius_pos h
  have he : dot x (project x p) =
      radius x * dot x p - (dot x p / radius x) * radius x ^ 2 := by
    rw [radius_sq]
    simp only [project,dot,coord,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [he]
  field_simp
  ring

namespace Law
variable (A : Law F)

def damp (x : Space n) :=
  A.γ * ((radius x^2)^(A.k-4*A.J)+(radius x^2)^A.k)

def rate (x : Space n) := radius x ^ A.d * (A.β x - A.damp x)

def angular (x : Space n) := radius x ^ A.d * (A.χ x * A.β x)

theorem radial (x : Space n) : dot x (F x) = A.rate x * radius x ^ 2 := by
  by_cases h : x = 0
  · simp [h,dot,coord,radius_zero]
  rw [A.equation x h]
  calc
    _ = radius x ^ A.d * (A.χ x * dot x (A.T x) +
        (A.β x - A.damp x)*radius x ^ 2) := by
      rw [radius_sq]
      simp only [dot,coord,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,damp,
        radius_sq,Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [A.tangent,rate]; ring

theorem outside {x : Space n} (hx : 1 ≤ radius x) :
    A.rate x ≤ -(A.γ/2 * radius x ^ A.d) := by
  have h₁ : 1 ≤ radius x ^ 2 := one_le_pow₀ hx
  have h₂ := (abs_le.mp (A.bounded x)).2
  rw [max_eq_right (one_le_pow₀ h₁)] at h₂
  have hk := pow_le_pow_right₀ h₁ A.order
  have h₃ : 1 ≤ (radius x ^ 2)^(A.k-4*A.J) := one_le_pow₀ h₁
  have h₄ : A.β x - A.damp x ≤ -(A.γ/2) := by
    unfold damp
    linarith [mul_le_mul_of_nonneg_left hk A.damping.le,
      mul_le_mul_of_nonneg_left h₃ A.damping.le, A.damping,
      mul_nonneg A.damping.le (pow_nonneg (sq_nonneg (radius x)) (4*A.J))]
  unfold rate
  linarith [mul_le_mul_of_nonneg_left h₄ (pow_nonneg (zero_le_one.trans hx) A.d)]

include A in
theorem inward : Inward F := by
  intro x hx
  have hp := zero_lt_one.trans_le hx
  have hg := A.damping
  rw [A.radial]
  exact mul_neg_of_neg_of_pos ((A.outside hx).trans_lt (neg_neg_of_pos (by positivity)))
    (by positivity)

include A in
theorem equilibrium (x : Space n) : F x = 0 ↔ x = 0 := by
  refine ⟨fun he => ?_,fun hx => hx.symm ▸ A.zero⟩
  by_contra hn
  have hp := radius_pos hn
  have hz : dot x (F x) = 0 := by simp [he,dot,coord]
  have hm : radius x ≤ 1 := le_of_not_gt (fun hh => (A.inward x hh.le).ne hz)
  rw [A.radial,rate] at hz
  have hr := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (sq_pos_of_pos hp).ne')).resolve_left (pow_pos hp _).ne'
  have hχ : 0 < A.χ x := by
    have h' : (radius x ^ 2) ^ (A.k - 4*A.J) ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hp.le hm)
    linarith [(abs_le.mp (A.parity x hm)).1]
  rw [A.equation x hn] at he
  change radius x ^ A.d • (A.χ x • A.T x + (A.β x - A.damp x) • x) = 0 at he
  rw [hr,zero_smul,add_zero] at he
  have hT := (smul_eq_zero.mp ((smul_eq_zero.mp he).resolve_left
    (pow_pos hp _).ne')).resolve_left hχ.ne'
  rw [A.stationary x hT,zero_sub,neg_eq_zero] at hr
  have hg := A.damping
  exact (show 0 < A.damp x by unfold damp; positivity).ne hr.symm

theorem unit_loss {x : Space n} (hx : radius x ≤ 1) :
    A.angular x - A.rate x ∈ Icc
      (radius x ^ A.d * (A.γ/2*(radius x ^ 2)^(A.k - 4*A.J)))
      (radius x ^ A.d * (3*A.γ*(radius x ^ 2)^(A.k - 4*A.J))) := by
  have hp : 0 ≤ radius x := Real.sqrt_nonneg _
  have hs : radius x ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hp hx⟩
  have hb := A.bounded x
  rw [max_eq_left (pow_le_one₀ hs.1 hs.2),mul_one] at hb
  obtain ⟨hl,hu⟩ := Barrier.loss_bounds A.damping hs (A.parity x hx) hb
  unfold angular rate damp
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl (pow_nonneg hp A.d),
    mul_le_mul_of_nonneg_left hu (pow_nonneg hp A.d)]

variable {x : Space n} {u : ℝ → Space n} {t : ℝ}

theorem log_deriv (hu : ODE.Solves F x u) (ht : 0 < t) (hp : u t ≠ 0) :
    HasDerivAt (fun s => log (radius (u s))) (A.rate (u t)) t := by
  have hd := (sq_deriv (hu.2 t ht.le)).hasDerivAt (Ici_mem_nhds ht)
  have hd' : HasDerivAt (fun s => radius (u s)^2) (2 * dot (u t) (F (u t))) t := hd
  have h := (hd'.log (sq_pos_of_pos (radius_pos hp)).ne').div_const 2
  rw [A.radial] at h
  have he : 2 * (A.rate (u t) * radius (u t)^2) / radius (u t)^2 / 2 = A.rate (u t) := by
    have := radius_pos hp
    field_simp
  rw [he] at h
  simpa [log_pow] using h

end Law
end Stability.Radial

namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Real
variable {n : ℕ} {F : Space n → Space n} {x : Space n}
    {u : ℝ → Space n} {t : ℝ}

/-- A nonzero initial point cannot reach the origin at finite time. -/
theorem avoid (hf : LocallyLipschitz F) (hz : F 0 = 0) (hu : ODE.Solves F x u)
    (hx : x ≠ 0) (ht : 0 ≤ t) : u t ≠ 0 := by
  intro he
  let B := u '' Icc 0 t
  have hc : IsCompact B := isCompact_Icc.image_of_continuousOn (hu.2.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hf.locallyLipschitzOn
  have hm : (0:Space n) ∈ B := ⟨t,right_mem_Icc.mpr ht,he⟩
  have hh : EqOn u (fun _ => 0) (Icc 0 t) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => B)
      (K := K) (fun _ _ => hK) (hu.2.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs => ?_) (fun s hs => ⟨s,Ioc_subset_Icc_self hs,rfl⟩)
      continuousOn_const (fun s _ => ?_) (fun _ _ => hm) he
    · exact ((hu.2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
    rw [hz]
    exact hasDerivWithinAt_const _ _ _
  exact hx (hu.1.symm.trans (hh (left_mem_Icc.mpr ht)))

/-- The quotient rule eliminates both radial damping and the projection
parallel to the radius. The last raw coordinate vanishes in the chart. -/
theorem Law.chart_deriv (A : Law F) (hu : ODE.Solves F x u) (ht : 0 < t)
    (i j : Fin (n+2)) (hw : coord (u t) j ≠ 0) (p : Space n)
    (hp : A.T (u t) = project (u t) p) (hpj : coord p j = 0) :
    HasDerivAt (fun s => coord (u s) i / coord (u s) j)
      (radius (u t)^A.d * A.χ (u t) * radius (u t) * coord p i / coord (u t) j) t := by
  have hne : u t ≠ 0 := by
    intro he
    apply hw
    simp [he,coord]
  have hd (l : Fin (n+2)) : HasDerivAt (fun s => coord (u s) l) (coord (F (u t)) l) t :=
    (coord_deriv (hu.2 t ht.le) l).hasDerivAt (Ici_mem_nhds ht)
  convert (hd i).div (hd j) hw using 1
  rw [A.equation _ hne,hp]
  simp only [project,coord,map_smul,map_sub,map_add,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
    smul_eq_mul] at hpj hw ⊢
  rw [hpj]
  have := radius_pos hne
  field_simp
  ring

end Stability.Radial
