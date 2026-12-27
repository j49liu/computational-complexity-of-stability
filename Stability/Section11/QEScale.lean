import Stability.Section11.QEDegree
import Stability.Section11.SturmTarski

/-! Positive rescaling leaves the doubled Sturm index unchanged.
Multiplying each cancellation by a square avoids parameter division. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial

def Scale (u p : ℝ[X]) := ∃ a : ℝ, 0 < a ∧ u = C a * p

namespace Scale
variable {p q u v r : ℝ[X]}

theorem refl (p : ℝ[X]) : Scale p p := ⟨1,one_pos,by simp⟩

theorem trans (h : Scale u p) (k : Scale p q) : Scale u q := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact ⟨a*b,mul_pos ha hb,by rw [map_mul,mul_assoc]⟩

theorem zero (h : Scale u p) : u = 0 ↔ p = 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  simp [ha.ne']

theorem info (h : Scale u p) : Line.info u = Line.info p := by
  obtain ⟨a,ha,rfl⟩ := h
  simp [Line.info,topSign,natDegree_C_mul ha.ne',leadingCoeff_mul,sgn_mul,sgn_pos ha]

theorem edge (h : Scale u p) (k : Scale v q) : boundary u v = boundary p q := by
  have he {x y : ℝ[X]} (hx : Scale x y) : topSign x = topSign y :=
    congrArg Prod.snd hx.info
  have hb {x y : ℝ[X]} (hx : Scale x y) : botSign x = botSign y := by
    simpa using congrArg Line.bottom hx.info
  rw [boundary,boundary,he h,he k,hb h,hb k]

theorem imod (h : Scale u p) (k : Scale v q) : Scale (u % v) (p % q) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  refine ⟨a,ha,?_⟩
  by_cases hq : q = 0
  · simp [hq]
  have hv := mul_ne_zero (C_ne_zero.mpr hb.ne') hq
  have he : C a * p % (C b * q) = C a * (p % q) % (C b * q) := by
    apply Polynomial.mod_eq_of_dvd_sub
    rw [← mul_sub,EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
    refine ⟨C (a / b) * (p / q),?_⟩
    conv_lhs => rw [← div_mul_cancel₀ a hb.ne',map_mul]
    ring
  rw [he,Polynomial.mod_eq_self_iff hv,degree_C_mul ha.ne',degree_C_mul hb.ne']
  exact degree_mod_lt p hq

theorem same (h : Scale u p) (k : Scale v q) (n : ℕ) :
    loop n u v = loop n p q := by
  induction n generalizing u v p q with
  | zero => rfl
  | succ n ih =>
    simp only [loop,k.zero,h.edge k,ih k (h.imod k)]

end Scale

def cancel (p q : ℝ[X]) :=
  C (q.leadingCoeff^2) * p -
    C (p.leadingCoeff*q.leadingCoeff) * X^(p.natDegree-q.natDegree) * q

theorem cancel_lt {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q.natDegree ≤ p.natDegree) : (cancel p q).degree < p.degree := by
  have hv := pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hq)
  have hu := mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have hd : (C (q.leadingCoeff^2) * p).degree = p.degree := degree_C_mul hv
  unfold cancel
  refine lt_of_lt_of_eq (degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr hv) hp) ?_) hd
  · rw [hd,degree_mul,degree_C_mul_X_pow _ hu,degree_eq_natDegree hp,degree_eq_natDegree hq,
      ← Nat.cast_add,Nat.sub_add_cancel h]
  · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,leadingCoeff_C_mul_X_pow]
    ring

theorem cancel_scale (p : ℝ[X]) {q : ℝ[X]} (hq : q ≠ 0) :
    Scale (cancel p q % q) (p % q) := by
  have hs : Scale (C (q.leadingCoeff^2) * p) p :=
    ⟨_,sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hq),rfl⟩
  have he : (C (q.leadingCoeff^2) * p) % q = cancel p q % q := by
    apply Polynomial.mod_eq_of_dvd_sub
    rw [cancel,sub_sub_cancel]
    exact dvd_mul_left _ _
  rw [← he]
  exact hs.imod (Scale.refl _)

end Stability.QE
