import Stability.Section03.LSCoding

/-! For a fixed polynomial template, specialization may cancel terms
at exceptional parameter values. The true degree stabilizes, since any
one nonzero coordinate of a top coefficient is a univariate polynomial. -/
noncomputable section
namespace Stability.Pulses.Word.Coding
open Plane Pad Power Euler Scalar Numeric Coordinate Filter
open Stability.Radial

def coefficient (l : Template.Table 2) (i : Multi 2) (e : ℕ) :=
  Power.read (Poly.coeff (Template.specialize l (natQ e)) i)

theorem coordinate_polynomial (l : Template.Table 2) (i : Multi 2)
    (φ : Module.Dual ℝ (Space 2)) :
    ∃ P : Polynomial ℝ, ∀ e : ℕ, φ (coefficient l i e) = P.eval (e:ℝ) := by
  induction l with
  | nil => exact ⟨0,fun e => by simp [coefficient,Template.specialize,Poly.coeff]⟩
  | cons p l ih =>
    obtain ⟨P,hP⟩ := ih
    by_cases he : p.1 = i
    · refine ⟨Polynomial.X^p.2.1 * Polynomial.C (φ (Power.read p.2.2)) + P,fun e => ?_⟩
      have h : coefficient (p::l) i e =
          (e:ℝ)^p.2.1 • Power.read p.2.2 + coefficient l i e := by
        simp only [coefficient,Template.specialize,List.map_cons,Poly.coeff,List.foldr_cons,
          he,ite_true,Poly.read_plus,Template.read_weighted,Template.qpow_val,nat_val]
      rw [h,map_add,map_smul,hP]
      simp; rw [mul_comm]
    · refine ⟨P,fun e => ?_⟩
      have h : coefficient (p::l) i e = coefficient l i e := by
        simp [coefficient,Template.specialize,Poly.coeff,he]
      rw [h,hP]

theorem persists {l : Template.Table 2} {i : Multi 2} {e₀ : ℕ}
    (h : coefficient l i e₀ ≠ 0) : ∀ᶠ e : ℕ in atTop, coefficient l i e ≠ 0 := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ h
  obtain ⟨P,hP⟩ := coordinate_polynomial l i φ
  have hp : P ≠ 0 := by
    intro he
    exact hφ (by rw [hP,he,Polynomial.eval_zero])
  have ht : Tendsto (fun e : ℕ => (e:ℝ)) atTop cofinite :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite
  filter_upwards [ht.eventually (Polynomial.eventually_eval_ne_zero_cofinite hp)] with e he
  intro hh
  exact he (by rw [← hP,hh,map_zero])

theorem stable_degree (l : Template.Table 2) {x : Space 2}
    (h : Template.eval l 0 x ≠ 0) :
    ∃ d : ℕ, ∀ᶠ e : ℕ in atTop, Poly.ExactDegree d (Poly.decode 2 (program l e)) := by
  let S := {d : ℕ | ∃ (e : ℕ) (i : Multi 2), degree i = d ∧ coefficient l i e ≠ 0}
  have hn : S.Nonempty := by
    by_contra hem
    have hz (i : Multi 2) : coefficient l i 0 = 0 := by
      by_contra hh
      exact hem ⟨degree i,0,i,rfl,hh⟩
    have hs := Poly.represents (Template.specialize l (natQ 0)) x
    change HasSum (fun i => monomial x i • coefficient l i 0) _ at hs
    simp only [hz,smul_zero,Template.evaluate,nat_val,Nat.cast_zero] at hs
    exact h (hs.unique hasSum_zero)
  have hb : BddAbove S := by
    refine ⟨Poly.bound (Poly.decode 2 (program l 0)),?_⟩
    rintro d ⟨e,i,rfl,hi⟩
    rw [← bound_constant l e,program,Poly.decode_encode]
    exact le_of_not_gt (fun h' => hi (Poly.beyond _ _ h'.le))
  obtain ⟨d,⟨e₀,i,hi,hp⟩,hd⟩ := hb.exists_isGreatest_of_nonempty hn
  refine ⟨d,?_⟩
  filter_upwards [persists hp] with e he
  rw [program,Poly.decode_encode]
  refine ⟨fun j hj => ?_,i,hi,he⟩
  by_contra hh
  exact hj.not_ge (hd (show degree j ∈ S from ⟨e,j,rfl,hh⟩))

end Stability.Pulses.Word.Coding
