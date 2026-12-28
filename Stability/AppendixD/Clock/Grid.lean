import Stability.AppendixD.Clock.Fractions

/-! # An explicit rational grid of interlacing zeros and poles

Taking successive positive integers in the tangent half-angle variable
fixes the grid independently of the input and of the parameter s. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real Offsets Set

def angle (a : ℝ) := 2 * arctan a

theorem angle_mono : StrictMono angle :=
  fun _ _ h => mul_lt_mul_of_pos_left (arctan_strictMono h) (by norm_num)

theorem angle_pos {a : ℝ} (ha : 0 < a) : 0 < angle a :=
  mul_pos (by norm_num) (arctan_pos.mpr ha)

theorem angle_lt (a : ℝ) : angle a < π := by
  unfold angle
  linarith [arctan_lt_pi_div_two a]

theorem angle_sin (a : ℝ) : sin (angle a) = 2*a/(1+a^2) := by
  rw [angle,sin_two_mul,sin_arctan,cos_arctan]
  have h : 0 < 1+a^2 := by positivity
  field_simp
  rw [Real.sq_sqrt h.le]

theorem angle_cos (a : ℝ) : cos (angle a) = (1-a^2)/(1+a^2) := by
  rw [angle,cos_two_mul,cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

namespace Grid
variable {m : ℕ}

def α (i : Fin m) : ℝ := 2*(i.val:ℝ)+1

def β (i : Fin m) : ℝ := 2*(i.val:ℝ)+2

theorem gap (i : Fin m) : α i < β i := by unfold α β; linarith

theorem separate (i j : Fin m) (h : i < j) : β i < α j := by
  have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold α β
  linarith

theorem α_mono : StrictMono (α (m := m)) :=
  fun i j hij => (gap i).trans (separate i j hij)

theorem β_mono : StrictMono (β (m := m)) :=
  fun i j hij => (separate i j hij).trans (gap j)

theorem disjoint (i j : Fin m) : α i ≠ β j := by
  rcases lt_or_ge j i with hj|hj
  · exact (separate j i hj).ne'
  exact ((gap i).trans_le (β_mono.monotone hj)).ne

theorem pole_sign (i : Fin m) : residue α β i < 0 := by
  apply mul_neg_of_neg_of_pos (sub_neg.mpr (gap i))
  apply Finset.prod_pos
  intro j hj
  rcases (Finset.mem_erase.mp hj).1.lt_or_gt with h|h
  · exact div_pos (sub_pos.mpr (separate j i h)) (sub_pos.mpr (α_mono h))
  exact div_pos_of_neg_of_neg (sub_neg.mpr ((α_mono h).trans (gap j))) (sub_neg.mpr (α_mono h))

theorem zero_sign (i : Fin m) : 0 < residue β α i := by
  apply mul_pos (sub_pos.mpr (gap i))
  apply Finset.prod_pos
  intro j hj
  rcases (Finset.mem_erase.mp hj).1.lt_or_gt with h|h
  · exact div_pos (sub_pos.mpr ((gap j).trans (β_mono h))) (sub_pos.mpr (β_mono h))
  exact div_pos_of_neg_of_neg (sub_neg.mpr (separate i j h)) (sub_neg.mpr (β_mono h))

def node (j : Endpoint m) := if j.2 then β j.1 else α j.1

def cut (j : Endpoint m) := angle (node j)

@[simp] theorem at_pole (i : Fin m) : cut (i,false) = angle (α i) := rfl
@[simp] theorem at_zero (i : Fin m) : cut (i,true) = angle (β i) := rfl

theorem interior (j : Endpoint m) : cut j ∈ Ioo 0 (2*π) := by
  have hp : 0 < node j := by unfold node; split <;> simp only [α,β] <;> positivity
  exact ⟨angle_pos hp,(angle_lt _).trans (by linarith [pi_pos])⟩

theorem order : Interlaces (cut (m := m)) :=
  ⟨fun i => angle_mono (gap i), fun i j h => angle_mono (separate i j h)⟩

def coeffAt (j : Endpoint m) :=
  (if j.2 then residue β α j.1 else residue α β j.1) / (1 + node j ^ 2)

theorem coeffAt_pole (i : Fin m) : coeffAt (i,false) < 0 :=
  div_neg_of_neg_of_pos (pole_sign i) (by positivity)

theorem coeffAt_zero (i : Fin m) : 0 < coeffAt (i,true) :=
  div_pos (zero_sign i) (by positivity)

def phaseConst (m : ℕ) := 2 - ∑ j : Endpoint m, coeffAt j * node j

def basePhase (m : ℕ) (x : ℝ) :=
  phaseConst m + ∑ j : Endpoint m, coeffAt j * cotHalf (x-cut j)

end Grid
end Stability.Isolation.Clock
