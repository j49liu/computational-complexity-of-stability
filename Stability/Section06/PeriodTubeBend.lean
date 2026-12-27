import Stability.Section06.PeriodSegmentPort

/-! # Routing around a slab in three coordinates

Above the slab, a curve initially moves straight up. It then bends
towards a common horizontal direction and comes down outside the
slab. On the interval where the height turns, the first transverse
coordinate has constant nonzero derivative. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Bend
open Filter Set Topology Real
open Stability.Period.Routing.Cross (U)
open Stability.Period.Section (E)
open scoped ContDiff


def shift (t : ℝ) := smoothTransition (4*t-1) * (t+(4-t)*smoothTransition (t-3))

def level (t : ℝ) := (1-smoothTransition (t-1))*(1+t)+smoothTransition (t-1)*(6-t)

def turn (q v : E) (σ t : ℝ) : U :=
  ![q 0 + shift t * v 0, q 1 + shift t * v 1, σ * level t]

variable {s t : ℝ} {v : E}

theorem shift_zero (h : t ≤ 1/4) : shift t = 0 := by
  rw [shift,smoothTransition.zero_of_nonpos (by linarith : 4*t-1 ≤ 0),zero_mul]

theorem shift_final (h : 4 ≤ t) : shift t = 4 := by
  rw [shift,smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-1),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ t-3)]
  ring

theorem shift_middle (h : t ∈ Icc (1/2:ℝ) 3) : shift t = t := by
  rw [shift,smoothTransition.one_of_one_le (by linarith [h.1] : 1 ≤ 4*t-1),
    smoothTransition.zero_of_nonpos (by linarith [h.2] : t-3 ≤ 0)]
  ring

theorem shift_early (ht : t < 1) : shift t < 1 := by
  rcases le_or_gt t (1/4) with h|h
  · rw [shift_zero h]; norm_num
  rw [shift,smoothTransition.zero_of_nonpos (by linarith : t-3 ≤ 0),mul_zero,add_zero]
  exact (mul_le_of_le_one_left (by linarith) (smoothTransition.le_one _)).trans_lt ht

theorem shift_late (ht : 2 < t) : 2 < shift t := by
  rcases le_or_gt 4 t with h|h
  · rw [shift_final h]; norm_num
  rw [shift,smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-1),one_mul]
  exact ht.trans_le (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr h.le) (smoothTransition.nonneg _)))

theorem level_early (h : t ≤ 1) : level t = 1+t := by
  simp [level,smoothTransition.zero_of_nonpos (by linarith : t-1 ≤ 0)]

theorem level_late (h : 2 ≤ t) : level t = 6-t := by
  simp [level,smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1)]

theorem level_ge (ht : t ∈ Icc (0:ℝ) 5) : 1 ≤ level t := by
  rcases le_or_gt t 1 with h|h
  · rw [level_early h]; linarith [ht.1]
  have ha := mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one (t-1))) ht.1
  have hb := mul_nonneg (smoothTransition.nonneg (t-1)) (sub_nonneg.mpr ht.2)
  unfold level
  linarith

theorem unique (hx : shift s = shift t) (hz : level s = level t) : s = t := by
  have step {a : ℝ} : (a < 1 ∧ shift a < 1 ∧ level a = 1+a) ∨
      (1 ≤ a ∧ a ≤ 2 ∧ shift a = a) ∨ (2 < a ∧ 2 < shift a ∧ level a = 6-a) := by
    rcases lt_or_ge a 1 with h|h
    · exact .inl ⟨h,shift_early h,level_early h.le⟩
    rcases le_or_gt a 2 with k|k
    · exact .inr (.inl ⟨h,k,shift_middle ⟨by linarith,by linarith⟩⟩)
    exact .inr (.inr ⟨k,shift_late k,level_late k.le⟩)
  rcases step (a := s) with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases step (a := t) with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> linarith

theorem smooth (q v : E) (σ : ℝ) : ContDiff ℝ ∞ (turn q v σ) := by
  have hs : ContDiff ℝ ∞ shift := by unfold shift; fun_prop
  have hl : ContDiff ℝ ∞ level := by unfold level; fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop

private theorem nonzero {γ : ℝ → U} {i : Fin 3} {a b : ℝ}
    (hd : DifferentiableAt ℝ γ t) (hb : b ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, γ s i = a + s*b) : deriv γ t ≠ 0 := by
  intro h
  have hz := (hasDerivAt_pi.mp hd.hasDerivAt i)
  have hd' : HasDerivAt (fun s => γ s i) b t := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa using (((hasDerivAt_id' t).mul_const b).const_add a)
  exact hb (hd'.unique hz |>.trans (congrFun h i))

theorem regular (q : E) (hv : v 0 ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    deriv (turn q v σ) t ≠ 0 := by
  have hd := (smooth q v σ).differentiable (by simp) t
  rcases lt_or_ge t 1 with h|h
  · apply nonzero (i := 2) (a := σ) hd hσ
    filter_upwards [gt_mem_nhds h] with s hs
    change σ * level s = _
    rw [level_early (le_of_lt hs)]
    ring
  rcases lt_or_ge 2 t with k|k
  · apply nonzero (i := 2) (a := 6*σ) hd (neg_ne_zero.mpr hσ)
    filter_upwards [lt_mem_nhds k] with s hs
    change σ * level s = _
    rw [level_late (le_of_lt hs)]
    ring
  apply nonzero (i := 0) (a := q 0) hd hv
  filter_upwards [Icc_mem_nhds (by linarith : (1:ℝ)/2 < t) (by linarith : t < 3)] with s hs
  change q 0 + shift s * v 0 = _
  rw [shift_middle hs]

variable {ι : Type*} {f : ι → E}

def ParallelFree (f : ι → E) (v : E) :=
  Function.Injective (fun i => f i 1 * v 0 - f i 0 * v 1)

theorem unique_turn (hf : ParallelFree f v) (hv : v 0 ≠ 0) {σ : ℝ} (hσ : σ ≠ 0)
    {i j : ι} (he : turn (f i) v σ s = turn (f j) v σ t) : i = j ∧ s = t := by
  have h₀ : f i 0 + shift s * v 0 = f j 0 + shift t * v 0 := congrFun he 0
  have h₁ : f i 1 + shift s * v 1 = f j 1 + shift t * v 1 := congrFun he 1
  have h₂ : σ * level s = σ * level t := congrFun he 2
  have hij : i = j := by
    apply hf
    dsimp
    linear_combination v 0 * h₁ - v 1 * h₀
  subst j
  exact ⟨rfl,unique (mul_right_cancel₀ hv (add_left_cancel h₀)) (mul_left_cancel₀ hσ h₂)⟩

def outer (f : ι → E) (v : E) (i : ι) := f i + (4:ℝ) • v

theorem direction [Finite ι] (hf : Function.Injective f) (M : ℝ) :
    ∃ v : E, v 0 ≠ 0 ∧ ParallelFree f v ∧ (∀ i, M < outer f v i 0) ∧
      Function.Injective (outer f v) := by
  obtain ⟨x,hx⟩ := (finite_range fun i => M - f i 0).bddAbove
  let r := |x|+1
  have hr : 0 < r := by unfold r; positivity
  let bad (p : ι × ι) := (f p.1 1*r - f p.2 1*r)/(f p.1 0 - f p.2 0)
  obtain ⟨s,hs⟩ := (finite_range bad).exists_notMem
  refine ⟨![r,s],hr.ne',?_,?_,fun i j he => hf (add_right_cancel he)⟩
  · intro i j he
    change f i 1*r - f i 0*s = f j 1*r - f j 0*s at he
    by_cases h : f i 0 = f j 0
    · rw [h] at he
      apply hf
      funext k
      fin_cases k
      · exact h
      · exact mul_right_cancel₀ hr.ne' (sub_left_inj.mp he)
    apply (hs ⟨(i,j),?_⟩).elim
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)
  · intro i
    change M < f i 0 + 4*r
    have h : M - f i 0 ≤ x := hx (mem_range_self i)
    unfold r
    linarith [le_abs_self x,abs_nonneg x]

end Stability.Period.Routing.Chart.Bend
