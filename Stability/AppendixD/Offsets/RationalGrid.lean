import Stability.AppendixD.Clock.Grid

/-! Rational data for the denominator of every regularized pulse.
The endpoints themselves need not be rational. -/
namespace Stability.Isolation.Clock.Grid
open Real Offsets

variable {m : ℕ}

def αQ (i : Fin m) : ℚ := 2*(i.val:ℚ)+1
def βQ (i : Fin m) : ℚ := 2*(i.val:ℚ)+2

def residueQ (a b : Fin m → ℚ) (i : Fin m) :=
  (a i-b i)*∏ j ∈ Finset.univ.erase i, (a i-b j)/(a i-a j)

def nodeQ (j : Endpoint m) : ℚ := if j.2 then βQ j.1 else αQ j.1
def coeffQ (j : Endpoint m) : ℚ :=
  (if j.2 then residueQ βQ αQ j.1 else residueQ αQ βQ j.1) / (1+nodeQ j^2)

def phaseConstQ (m : ℕ) : ℚ := 2 - ∑ j : Endpoint m, coeffQ j * nodeQ j
def sinQ (j : Endpoint m) : ℚ := 2*nodeQ j/(1+nodeQ j^2)
def cosQ (j : Endpoint m) : ℚ := (1-nodeQ j^2)/(1+nodeQ j^2)

@[simp] theorem cast_αQ (i : Fin m) : (αQ i:ℝ) = α i := by simp [αQ,α]
@[simp] theorem cast_βQ (i : Fin m) : (βQ i:ℝ) = β i := by simp [βQ,β]

@[simp] theorem cast_nodeQ (j : Endpoint m) : (nodeQ j:ℝ) = node j := by
  rcases j with ⟨i,_|_⟩ <;> simp [nodeQ,node]

@[simp] theorem cast_coeffQ (j : Endpoint m) : (coeffQ j:ℝ) = coeffAt j := by
  simp [coeffQ,coeffAt,residueQ,residue,apply_ite]

@[simp] theorem cast_phaseConstQ (m : ℕ) : (phaseConstQ m:ℝ) = phaseConst m := by
  simp [phaseConstQ,phaseConst]

@[simp] theorem cast_sinQ (j : Endpoint m) : (sinQ j:ℝ) = sin (cut j) := by
  simp [sinQ,cut,angle_sin]

@[simp] theorem cast_cosQ (j : Endpoint m) : (cosQ j:ℝ) = cos (cut j) := by
  simp [cosQ,cut,angle_cos]

theorem sin_half_sq (j : Endpoint m) (t : ℝ) :
    sin ((t-cut j)/2)^2 = (1-(cos t*cosQ j+sin t*sinQ j))/2 := by
  have h := Real.cos_two_mul' ((t-cut j)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_sub] at h
  rw [cast_cosQ,cast_sinQ]
  linarith [sin_sq_add_cos_sq ((t-cut j)/2)]

theorem cos_half_sq (j : Endpoint m) (t : ℝ) :
    cos ((t-cut j)/2)^2 = (1+(cos t*cosQ j+sin t*sinQ j))/2 := by
  have h := Real.cos_two_mul ((t-cut j)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_sub] at h
  rw [cast_cosQ,cast_sinQ]
  linarith

theorem node_ge_one (j : Endpoint m) : 1 ≤ node j := by
  unfold node
  split <;> simp only [α,β] <;> linarith [Nat.cast_nonneg (α := ℝ) j.1.val]

end Stability.Isolation.Clock.Grid
