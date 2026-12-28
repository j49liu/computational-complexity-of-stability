import Stability.AppendixD.Clock.Averages

/-! # Independent control of the first and second harmonics

The offsets below are in turns. All entries are retained at zero
amplitude, so the length depends only on the Fourier support. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real

def character (k a : ℝ) := osc k (2*π*a)

@[simp] theorem character_norm (k a : ℝ) : ‖character k a‖ = 1 := osc_norm _ _

theorem character_add (k a b : ℝ) :
    character k (a+b) = character k a * character k b := by
  rw [character,mul_add,osc_add]
  rfl

theorem character_double (a : ℝ) : character 2 a = character 1 (2*a) := by
  unfold character osc
  ring_nf

theorem character_quarter (a : ℝ) :
    character 1 (a+1/4) = character 1 a * Complex.I := by
  rw [character_add]
  have h : character 1 (1/4) = Complex.I := by
    rw [character,osc,one_mul,show 2*π*(1/4) = π/2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [h]

theorem character_half (a : ℝ) : character 1 (a+1/2) = -character 1 a := by
  rw [show a+1/2 = a+1/4+1/4 by ring,character_quarter,character_quarter, mul_assoc,
    ← sq,Complex.I_sq,mul_neg_one]

theorem character_quarter' (a : ℝ) : character 2 (a+1/4) = -character 2 a := by
  rw [character_double,show 2*(a+1/4) = 2*a+1/2 by ring,character_half,character_double]

theorem character_half' (a : ℝ) : character 2 (a+1/2) = character 2 a := by
  rw [show a+1/2 = a+1/4+1/4 by ring,character_quarter',character_quarter',neg_neg]

private theorem character_diff (p d : ℝ) :
    character 1 (p-1/4+d) - character 1 (p-1/4+ -d) =
      2 * character 1 p * (sin (2*π*d) : ℂ) := by
  have h : character 1 d - character 1 (-d) = 2 * (sin (2*π*d) : ℂ) * Complex.I := by
    simp only [character,osc,one_mul,mul_neg,Complex.ofReal_neg]
    rw [← Complex.cos_add_sin_I,← Complex.cos_sub_sin_I,Complex.ofReal_sin]
    ring
  have hp : character 1 (p-1/4) * Complex.I = character 1 p := by
    rw [← character_quarter,sub_add_cancel]
  rw [character_add,character_add,← mul_sub,h,← hp]
  ring

def harmonics (k : ℝ) (A : List ℝ) := (A.map (character k)).sum

@[simp] theorem harmonics_append (k : ℝ) (A B : List ℝ) :
    harmonics k (A ++ B) = harmonics k A + harmonics k B := by
  simp [harmonics]

def quarters (a : ℝ) := [a,a+1/4,a+1/2,a+1/2+1/4]

theorem quarters_cancel {k : ℝ} (hk : k = 1 ∨ k = 2) (a : ℝ) :
    harmonics k (quarters a) = 0 := by
  rcases hk with rfl | rfl
  · simp only [harmonics,quarters,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      character_quarter,character_half]
    ring
  simp only [harmonics,quarters,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    character_quarter',character_half']
  ring

def firstHalf (p d : ℝ) :=
  let x := p-1/4+d
  let y := p-1/4+ -d
  [x,x+1/4,y+1/2,y+1/2+1/4]

def firstBlock (p d : ℝ) := firstHalf p d ++ firstHalf (p-1/4) d

def secondBlock (p d : ℝ) :=
  let x := (p-1/4+d)/2
  let y := (p-1/4+ -d)/2
  [x,x+1/2,y+1/4,y+1/4+1/2]

theorem firstHalf_sum (p d : ℝ) :
    harmonics 1 (firstHalf p d) =
      (1+Complex.I) * (2 * character 1 p * (sin (2*π*d) : ℂ)) := by
  rw [← character_diff]
  simp only [harmonics,firstHalf,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    character_quarter,character_half]
  ring

theorem first_active (p d : ℝ) :
    harmonics 1 (firstBlock p d) = 4 * character 1 p * (sin (2*π*d) : ℂ) := by
  have hp : character 1 (p-1/4) * Complex.I = character 1 p := by
    rw [← character_quarter,sub_add_cancel]
  rw [firstBlock,harmonics_append,firstHalf_sum,firstHalf_sum,← hp]
  linear_combination 2 * character 1 (p-1/4) * (sin (2*π*d) : ℂ) * Complex.I_sq

theorem first_inactive (p d : ℝ) : harmonics 2 (firstBlock p d) = 0 := by
  rw [firstBlock,harmonics_append]
  simp only [harmonics,firstHalf,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,character_quarter',character_half']
  ring

theorem second_inactive (p d : ℝ) : harmonics 1 (secondBlock p d) = 0 := by
  simp only [harmonics,secondBlock,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    character_half]
  ring

theorem second_active (p d : ℝ) :
    harmonics 2 (secondBlock p d) = 4 * character 1 p * (sin (2*π*d) : ℂ) := by
  have h (x : ℝ) : character 2 (x/2) = character 1 x := by
    rw [character_double,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [harmonics,secondBlock,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    character_half',character_quarter',h]
  linear_combination 2 * character_diff p d

end Stability.Isolation.Clock
