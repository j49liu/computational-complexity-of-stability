import Stability.Section05.PeriodClosed

/-! # Subdivision and reversal for the fundamental matrix -/
noncomputable section
namespace Stability.Period.Pole
open Set
open scoped Matrix.Norms.Operator

theorem mon_mul {A U : ℝ → M} (h : ContinuousOn A Picard.I)
    (hu : ∀ t ∈ Picard.I, HasDerivAt U (A t * U t) t) : mon A * U 0 = U 1 := by
  let P := fundamental A
  have hp : Parallel A P := fundamental_solves h
  obtain ⟨Q,hq,dq⟩ := inverse_exists h
  have aux (Y : ℝ → M) (hy : ∀ t ∈ Picard.I, HasDerivAt Y (A t * Y t) t) :
      Q 1 * Y 1 = Y 0 := by
    have hh : Q 0 * Y 0 = Q 1 * Y 1 := by
      apply Angle.endpoints (f := fun t => Q t * Y t) zero_le_one
      intro t ht
      convert! (dq t ht).mul (hy t ht) using 1
      noncomm_ring
    rw [← hh,hq,one_mul]
  have hi : mon A * Q 1 = 1 := mul_eq_one_comm.mp ((aux P hp.2).trans hp.1)
  rw [← aux U hu,← mul_assoc,hi,one_mul]

def rev (A : ℝ → M) (t : ℝ) := -(A (1-t))
def firstHalf (A : ℝ → M) (t : ℝ) := (2:ℝ)⁻¹ • A (t/2)
def lastHalf (A : ℝ → M) (t : ℝ) := (2:ℝ)⁻¹ • A ((1+t)/2)

theorem rev_cont {A : ℝ → M} (h : ContinuousOn A Picard.I) :
    ContinuousOn (rev A) Picard.I :=
  (h.comp (f := fun t => 1-t) (by fun_prop) (fun t ht =>
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)).neg

theorem reversed {A : ℝ → M} (h : ContinuousOn A Picard.I) :
    mon (rev A) * mon A = 1 := by
  have hu := fundamental_solves h
  have hd (t) (ht : t ∈ Picard.I) :
      HasDerivAt (fun s => fundamental A (1-s)) (rev A t * fundamental A (1-t)) t := by
    have ht' : 1-t ∈ Picard.I := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hv := (hu.2 _ ht').scomp t ((hasDerivAt_id' t).const_sub 1)
    rw [rev,neg_mul]
    rw [neg_smul,one_smul] at hv
    exact hv
  have h' := mon_mul (U := fun s => fundamental A (1-s)) (rev_cont h) hd
  rw [sub_zero,sub_self,hu.1] at h'
  exact h'

theorem halves {A : ℝ → M} (h : ContinuousOn A Picard.I) :
    mon (lastHalf A) * mon (firstHalf A) = mon A := by
  have h₁ : MapsTo (fun t => t/2) Picard.I Picard.I := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have h₂ : MapsTo (fun t => (1+t)/2) Picard.I Picard.I := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hu := fundamental_solves h
  have a : mon (firstHalf A) = fundamental A (1/2) := by
    apply mon_eq (A := firstHalf A) (U := fun t => fundamental A (t/2))
      ((h.comp (by fun_prop) h₁).const_smul (2:ℝ)⁻¹)
    refine ⟨by simp [hu.1],?_⟩
    intro t ht
    have hv := (hu.2 _ (h₁ ht)).scomp t ((hasDerivAt_id' t).div_const 2)
    rw [one_div] at hv
    rw [firstHalf,smul_mul_assoc]
    exact hv
  have hd (t) (ht : t ∈ Picard.I) :
      HasDerivAt (fun s => fundamental A ((1+s)/2))
        (lastHalf A t * fundamental A ((1+t)/2)) t := by
    have hv := (hu.2 _ (h₂ ht)).scomp t (((hasDerivAt_id' t).const_add 1).div_const 2)
    rw [one_div] at hv
    rw [lastHalf,smul_mul_assoc]
    exact hv
  have hh := mon_mul (A := lastHalf A) (U := fun t => fundamental A ((1+t)/2))
    ((h.comp (by fun_prop) h₂).const_smul (2:ℝ)⁻¹) hd
  rw [add_zero,show (1+(1:ℝ))/2=1 by norm_num] at hh
  rw [a]
  exact hh

theorem ray_cancel {e : ℂ} (he : e ^ 2 = 1) : back (-e) * along e = 1 := by
  have heq : pull (inRay (-e)) (speed (-e)) = rev (pull (outRay e) (speed e)) := by
    funext t
    have ht : inRay (-e) t = outRay e (1-t) := by
      rw [inRay,outRay]
      push_cast
      ring
    rw [pull,rev,pull,ht,speed,speed,mul_neg,neg_smul]
  unfold back along
  rw [heq]
  apply reversed
  apply (out_arc e).pull
  intro t _
  simpa [blend] using out_safe he 1 t

theorem ray_cancel' {e : ℂ} (he : e ^ 2 = 1) : along (-e) * back e = 1 := by
  rw [mul_eq_one_comm]
  simpa only [neg_neg] using ray_cancel (e := -e) (by rw [neg_sq,he])

theorem closed_pair {e : ℂ} (he : e ^ 2 = 1) :
    closed (-e) * closed e = back (-e) * (semi (-e) * semi e) * along e := by
  unfold closed
  rw [mul_assoc (back (-e)),mul_assoc (semi (-e)),← mul_assoc (along (-e)),ray_cancel' he,
    one_mul]
  simp only [mul_assoc]

end Stability.Period.Pole
