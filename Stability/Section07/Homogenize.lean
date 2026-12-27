import Stability.Section07.ColumnBounds

/-! Homogenization on both hemispheres. All coefficients use the same
extra parameter and the exponent can be increased to either parity.
The positive spare power forces zero on the equator. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Filter Topology

abbrev U := Fin 3 → ℝ
abbrev Polynomial := MvPolynomial (Option (Fin 3)) ℚ

def readAt (a : ℝ) (u : U) : Polynomial →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun i => i.elim a u)

def w : Fin 4 := Fin.last 3
def vertical (x : E) := coord x w
def point (x : E) : U := fun i => coord x i.castSucc / vertical x

def embed (u : U) : E := sep 2 (Fin.snoc u 1)
def inclusion (u : U) : E := sep 2 (Fin.snoc u 0)

@[simp] theorem embed_w (u : U) : vertical (embed u) = 1 := by
  simp only [vertical,w,coord,embed,LinearIsometryEquiv.symm_apply_apply,Fin.snoc_last]
@[simp] theorem point_embed (u : U) : point (embed u) = u := by
  funext i
  rw [point,embed_w,div_one]
  simp only [coord,embed,LinearIsometryEquiv.symm_apply_apply,
    Fin.snoc_castSucc]

@[simp] theorem inclusion_coord (u : U) (i : Fin 3) :
    coord (inclusion u) i.castSucc = u i := by simp [coord,inclusion]

@[simp] theorem inclusion_w (u : U) : coord (inclusion u) w = 0 := by
  simp only [coord,w,inclusion,LinearIsometryEquiv.symm_apply_apply,Fin.snoc_last]

theorem point_unit {x : E} (hx : vertical x ≠ 0) :
    point (Columns.unit x) = point x := by
  have hr := radius_pos (show x ≠ 0 from fun h => hx (by simp [h,vertical,coord]))
  funext i
  simp only [point,Columns.unit,vertical,coord,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero hr.ne')]

def homogenize (f : Polynomial) (d : ℕ) (a : ℝ) (x : E) :=
  vertical x ^ d * readAt a (point x) f

theorem homogeneous (f : Polynomial) :
    ∀ᶠ d : ℕ in atTop, Form d (homogenize f d) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    filter_upwards with d
    have h := ((Form.axis w).pow d).mul (Form.rat q)
    rw [one_mul,add_zero] at h
    exact h.congr fun a x => by simp [homogenize,vertical,readAt]
  | add f g ih jh =>
    filter_upwards [ih,jh] with d hf hg
    exact (hf.add hg).congr fun a x => by simp [homogenize,mul_add]
  | mul_X f i ih =>
    cases i with
    | none =>
      filter_upwards [ih] with d hf
      exact hf.param.congr fun a x => by simp [homogenize,readAt]; ring
    | some i =>
      obtain ⟨d,hd⟩ := eventually_atTop.mp ih
      filter_upwards [eventually_ge_atTop (d+2)] with n hn
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      apply ((hd n (by omega)).var i.castSucc).congr
      intro a x
      have hX : readAt a (point x) (.X (some i)) = coord x i.castSucc / vertical x := by
        simp [readAt,point]
      rw [homogenize,homogenize,map_mul,hX,pow_succ]
      by_cases h : vertical x = 0
      · simp [h,zero_pow (by omega : n ≠ 0)]
      field_simp

theorem homogeneous_column (f : Fin 3 → Polynomial) :
    ∀ᶠ d : ℕ in atTop, VectorForm d
      (fun a x => inclusion fun i => homogenize (f i) d a x) := by
  filter_upwards [eventually_all.mpr fun i => homogeneous (f i)] with d hd
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [← show w = Fin.last 3 from rfl,inclusion_w] using Form.zero d
  simpa only [inclusion_coord] using hd j

end Stability.Radial.Lift
