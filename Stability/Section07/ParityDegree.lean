import Stability.Section07.Columns

/-! Exact physical degrees for the two choices of the tangential
multiplier. Using the final coordinate for the correction lets the
leading coefficient be tested at any point off the equator. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Finset

variable {l J : ℕ}

namespace Columns

variable (C : Columns l J)

theorem lower (p k : ℕ) (γ : ℚ) (hJ : 0 < J) (hk : 4*J < k) :
    Supported (· < order l p k) (C.basic p k γ) := by
  apply Supported.add
  · apply Supported.sum (Z := C.part p)
    intro j hj
    rw [mem_range] at hj
    exact (C.part_form p j).supported (by unfold order; omega)
  exact (loss_form _ _ _ _).supported (by unfold order; omega)

theorem plain_below (p k : ℕ) (γ : ℚ) (hk : 4*J < k) :
    Supported (· < order l p k + 1) (C.plain p k γ) := by
  apply Supported.add ((loss_form _ _ _ _).supported (by omega))
  apply Supported.add
  · apply Supported.sum (Z := C.part p)
    intro j hj
    rw [mem_range] at hj
    exact (C.part_form p j).supported (by unfold order; omega)
  exact (loss_form _ _ _ _).supported (by unfold order; omega)

theorem loss_nonzero (l p k : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) (b : ℝ) :
    loss l p k γ b ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  intro he
  have h := congrFun he x
  have hr := radius_pos hx
  exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hγ.ne') (by positivity)) hx h

/-- The condition on the highest angular coefficient before projection. -/
def Leading (a : ℕ → QCode) (w : Fin 4) :=
  ∀ e, ∃ x, coord x w ≠ 0 ∧ coord (C.A (4*J) (val (a e)) x) w = 0 ∧
    C.A (4*J) (val (a e)) x ≠ 0

theorem boost_nonzero (p k : ℕ) {a : ℕ → QCode} {w : Fin 4} (hn : C.Leading a w)
    (e : ℕ) : C.boost p k w (4*J) (val (a e)) ≠ 0 := by
  obtain ⟨x,hw,hz,h⟩ := hn e
  have hx : x ≠ 0 := fun he => hw (by simp [he,coord])
  have hr := radius_pos hx
  intro he
  apply (show C.boost p k w (4*J) (val (a e)) x ≠ 0 from ?_) (congrFun he x)
  exact smul_ne_zero (div_ne_zero (pow_ne_zero _ hw) (by norm_num))
    (smul_ne_zero (by positivity) (C.stem_ne hw hz h))

def degreeOf (l p k : ℕ) (i : Option (Fin 4)) :=
  order l p k + if i.isSome then 1 else 0

theorem exact_table (p k : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) {a : ℕ → QCode} {w : Fin 4}
    (hJ : 0 < J) (hk : 4*J < k) (hn : C.Leading a w) (i : Option (Fin 4))
    (hi : i = none ∨ i = some w) :
    ∃ L : Template.Table 2, Template.eval L = C.field p k γ i ∧
      ∀ e, Poly.ExactDegree (degreeOf l p k i) (Template.specialize L (a e)) := by
  rcases hi with rfl | rfl
  · obtain ⟨u,hu,h⟩ := Supported.exact_layer (loss_form l p k γ) (C.lower p k γ hJ hk)
      a (fun _ => loss_nonzero _ _ _ hγ _)
    exact ⟨u,by funext b x; simp [field,plain,hu],h⟩
  have ht := C.boost_form p k w (4*J)
  rw [show 2*k+1-8*J+order l p (4*J) = order l p k+1 by unfold order; omega] at ht
  have hl : Supported (· < order l p k + 1)
      (fun b x => ∑ j ∈ range (4*J), C.boost p k w j b x) := by
    apply Supported.sum (Z := C.boost p k w)
    intro j hj
    rw [mem_range] at hj
    exact (C.boost_form p k w j).supported (by unfold order; omega)
  obtain ⟨u,hu,h⟩ := Supported.exact_layer ht ((C.plain_below p k γ hk).add hl) a
    (C.boost_nonzero p k hn)
  refine ⟨u,?_,h⟩
  funext b x
  rw [hu]
  simp only [field,sum_range_succ]
  abel

theorem all_degrees (l p k₀ : ℕ) (w : Fin 4) {d : ℕ} (hd : order l p k₀ ≤ d) :
    ∃ k ≥ k₀, ∃ i, (i = none ∨ i = some w) ∧ degreeOf l p k i = d := by
  refine ⟨k₀+(d-order l p k₀)/2,by omega,?_⟩
  by_cases h : (d-order l p k₀)%2 = 0
  · refine ⟨none,Or.inl rfl,?_⟩
    simp [degreeOf,order] at *
    omega
  refine ⟨some w,Or.inr rfl,?_⟩
  simp [degreeOf,order] at *
  omega

end Columns
end Stability.Radial.Lift
