import Stability.Section06.PeriodOpen

/-! # Clearing the chart cross product in Lemma 6.2

Represent both differential rows with a single rational polynomial
denominator. The cross product of the numerator rows then incorporates
the square of that denominator. The additional factor from the complex
marker vanishes exactly on the marker's zero set. -/

noncomputable section
namespace Stability.Period.Routing.Cross
open Matrix

abbrev U := Point (Fin 3)
abbrev Poly := MvPolynomial (Fin 3) ℚ
abbrev Form := U →L[ℝ] ℝ

def row (ω : Form) : U := fun i => ω (Pi.single i 1)

theorem row_apply (ω : Form) (v : U) : ω v = row ω ⬝ᵥ v := by
  have he : ∑ i, v i • (Pi.single i 1 : U) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← he,map_sum]
  simp [row,dotProduct,mul_comm]

def eval (P : Fin 3 → Poly) (x : U) : U := fun i => read (P i) x

def marker (R Y : Poly) (x : U) : ℂ := read R x + (read Y x:ℂ) * Complex.I

def field (R Y : Poly) (P B : Fin 3 → Poly) (i : Fin 3) :=
  (R^2 + Y^2)^2 * (P ⨯₃ B) i

theorem eval_cross (P B : Fin 3 → Poly) (x : U) :
    eval (P ⨯₃ B) x = eval P x ⨯₃ eval B x := by
  funext i
  fin_cases i <;> simp [eval,cross_apply,read]

theorem eval_field (R Y : Poly) (P B : Fin 3 → Poly) (x : U) :
    eval (field R Y P B) x = ‖marker R Y x‖^4 • (eval P x ⨯₃ eval B x) := by
  have h : ‖marker R Y x‖^4 = read ((R^2+Y^2)^2) x := by
    rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,Complex.sq_norm,Complex.normSq_apply]
    simp [marker,read,pow_two]
  rw [h,← eval_cross]
  funext i
  simp [field,read,eval]

theorem clear {a b : U} {P B : Fin 3 → Poly} {d : ℝ} {x : U}
    (ha : eval P x = d • a) (hb : eval B x = d • b) :
    eval (P ⨯₃ B) x = d^2 • (a ⨯₃ b) := by
  rw [eval_cross,ha,hb,map_smul,map_smul,LinearMap.smul_apply,smul_smul,pow_two]

theorem tangent {a b : Form} {v : U} {d : ℝ} (hv : v = d • (row a ⨯₃ row b)) :
    a v = 0 ∧ b v = 0 ∧
      ∀ l : Form, l v = d * Matrix.det ![row l,row a,row b] := by
  subst v
  refine ⟨?_,?_,fun l => ?_⟩ <;>
    rw [row_apply,dotProduct_smul] <;> simp [triple_product_eq_det]

theorem orientation {l a b : Form} {v : U} {d : ℝ} (hd : 0 < d)
    (hv : v = d • (row a ⨯₃ row b)) :
    (0 < l v ↔ 0 < Matrix.det ![row l,row a,row b]) ∧
    (l v < 0 ↔ Matrix.det ![row l,row a,row b] < 0) := by
  rw [(tangent hv).2.2 l]
  constructor
  · constructor
    · intro h
      by_contra! hn
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le hn)
    · exact mul_pos hd
  · constructor
    · intro h
      by_contra! hn
      exact h.not_ge (mul_nonneg hd.le hn)
    · exact mul_neg_of_pos_of_neg hd

/-- Clear both rows on the same neighborhood. The orientation comparison
holds simultaneously for every test covector, including the phase derivative. -/
theorem polynomial_cross {K : Set U} (a b : U → Form)
    (ha : ∀ i, Regular K (fun x => row (a x) i))
    (hb : ∀ i, Regular K (fun x => row (b x) i)) (R Y : Poly) :
    ∃ (D : Poly) (H G : Fin 3 → Poly) (V : Set U), IsOpen V ∧ K ⊆ V ∧
      (∀ i, G i = (R^2+Y^2)^2 * H i) ∧
      (∀ x, marker R Y x = 0 → eval G x = 0) ∧
      ∀ x ∈ V, read D x ≠ 0 ∧
        eval H x = read D x ^ 2 • (row (a x) ⨯₃ row (b x)) ∧
        eval G x = (‖marker R Y x‖^4 * read D x ^ 2) • (row (a x) ⨯₃ row (b x)) ∧
        a x (eval G x) = 0 ∧ b x (eval G x) = 0 ∧
        (∀ l : Form, 0 < Matrix.det ![row l,row (a x),row (b x)] →
          0 < l (eval H x) ∧ (marker R Y x ≠ 0 → 0 < l (eval G x) ∧ eval G x ≠ 0)) ∧
        (marker R Y x ≠ 0 → ∀ l : Form,
          (0 < l (eval G x) ↔ 0 < Matrix.det ![row l,row (a x),row (b x)]) ∧
          (l (eval G x) < 0 ↔ Matrix.det ![row l,row (a x),row (b x)] < 0)) := by
  let z (x : U) : Point (Fin 3 ⊕ Fin 3) := Sum.elim (row (a x)) (row (b x))
  have hz : ∀ i, Regular K (fun x => z x i) := by
    rintro (i|i)
    · exact ha i
    · exact hb i
  obtain ⟨D,P,V,hV,hK,hP⟩ := common_denominator (q := z) hz
  let A := fun i : Fin 3 => P (.inl i)
  let B := fun i : Fin 3 => P (.inr i)
  refine ⟨D,A ⨯₃ B,field R Y A B,V,hV,hK,fun _ => rfl,?_,?_⟩
  · intro x hx
    simp [eval_field,hx]
  intro x hx
  obtain ⟨hd,h⟩ := hP x hx
  have hA : eval A x = read D x • row (a x) := by
    funext i
    exact (h (.inl i)).symm.trans (mul_comm ..)
  have hB : eval B x = read D x • row (b x) := by
    funext i
    exact (h (.inr i)).symm.trans (mul_comm ..)
  have he : eval (field R Y A B) x = (‖marker R Y x‖^4 * read D x ^ 2) •
      (row (a x) ⨯₃ row (b x)) := by
    rw [eval_field,← eval_cross,clear hA hB,smul_smul]
  have orient := fun (hq : marker R Y x ≠ 0) (l : Form) =>
    orientation (l := l) (mul_pos (pow_pos (norm_pos_iff.mpr hq) _) (sq_pos_of_ne_zero hd)) he
  refine ⟨hd,clear hA hB,he,(tangent he).1,(tangent he).2.1,?_,orient⟩
  intro l hpos
  refine ⟨(orientation (l := l) (sq_pos_of_ne_zero hd) (clear hA hB)).1.mpr hpos,?_⟩
  intro hq
  have hl := (orient hq l).1.mpr hpos
  refine ⟨hl,fun hzero => ?_⟩
  rw [hzero,map_zero] at hl
  exact lt_irrefl _ hl

end Stability.Period.Routing.Cross
