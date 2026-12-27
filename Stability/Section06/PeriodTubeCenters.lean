import Stability.Section06.PeriodSection

/-! # Simultaneous smooth motion of finitely many planar centers -/
noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology
open Stability.Period.Section (E)
open scoped ContDiff

variable {ι : Type*} {M : ℝ} {f g k : ι → E}

def CenterMotion (M : ℝ) (f g : ι → E) : Prop :=
  ∃ h : ι → ℝ → E, (∀ i, ContDiff ℝ ∞ (h i)) ∧
    (∀ i t, t ≤ 1/4 → h i t = f i) ∧ (∀ i t, 3/4 ≤ t → h i t = g i) ∧
    (∀ i t, M < h i t 0) ∧ ∀ t, Function.Injective (fun i => h i t)

namespace CenterMotion

theorem symm (h : CenterMotion M f g) : CenterMotion M g f := by
  obtain ⟨h,hc,h₀,h₁,hM,hi⟩ := h
  exact ⟨fun i t => h i (1-t),fun i => (hc i).comp (contDiff_const.sub contDiff_id),
    fun i t ht => h₁ i _ (by linarith),fun i t ht => h₀ i _ (by linarith),
    fun i t => hM i _,fun t => hi _⟩

/-- The two motions are stationary on opposite sides of the joining time.
Their sum, translated by the common configuration, gives a smooth join. -/
theorem trans (h : CenterMotion M f g) (h' : CenterMotion M g k) : CenterMotion M f k := by
  obtain ⟨p,pc,p₀,p₁,pM,pi⟩ := h
  obtain ⟨q,qc,q₀,q₁,qM,qi⟩ := h'
  let r (i : ι) (t : ℝ) := p i (4*t-1) + q i (4*t-2) - g i
  have hl (i : ι) (t : ℝ) (ht : t ≤ 1/2) : r i t = p i (4*t-1) := by
    unfold r
    rw [q₀ i (4*t-2) (by linarith),add_sub_cancel_right]
  have hr (i : ι) (t : ℝ) (ht : 1/2 ≤ t) : r i t = q i (4*t-2) := by
    unfold r
    rw [p₁ i (4*t-1) (by linarith),add_sub_cancel_left]
  refine ⟨r,?_,fun i t ht => (hl i t (by linarith)).trans (p₀ i _ (by linarith)),
    fun i t ht => (hr i t (by linarith)).trans (q₁ i _ (by linarith)),?_,?_⟩
  · intro i
    unfold r
    fun_prop
  · intro i t
    rcases le_total t (1/2) with ht|ht
    · rw [hl i t ht]
      exact pM i _
    · rw [hr i t ht]
      exact qM i _
  · intro t i j he
    change r i t = r j t at he
    rcases le_total t (1/2) with ht|ht
    · rw [hl i t ht,hl j t ht] at he
      exact pi _ he
    · rw [hr i t ht,hr j t ht] at he
      exact qi _ he

theorem linear (hf : ∀ i, M < f i 0) (hg : ∀ i, M < g i 0)
    (hi : ∀ s : ℝ, Function.Injective (fun i => (1-s) • f i + s • g i)) :
    CenterMotion M f g := by
  let w (t : ℝ) := Real.smoothTransition (2*t-1/2)
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2*t-1/2) by fun_prop)
  refine ⟨fun i t => (1-w t) • f i + w t • g i,?_,?_,?_,?_,fun t => hi _⟩
  · exact fun _ => ((contDiff_const.sub hw).fun_smul contDiff_const).add
      (hw.fun_smul contDiff_const)
  · intro i t ht
    have he : w t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [he]
  · intro i t ht
    have he : w t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [he]
  · intro i t
    have hp : 0 ≤ 1 - w t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hn : 0 ≤ w t := Real.smoothTransition.nonneg _
    exact (convex_Ioi M (show f i 0 ∈ Ioi M from hf i) (show g i 0 ∈ Ioi M from hg i)
      hp hn (sub_add_cancel 1 (w t)))

theorem fixed_coordinate (hf : ∀ i, M < f i 0) (hg : ∀ i, M < g i 0)
    (d : Fin 2) (hi : Function.Injective (fun i => f i d)) (he : ∀ i, g i d = f i d) :
    CenterMotion M f g := by
  apply linear hf hg
  intro s i j h
  apply hi
  have e := congrFun h d
  simp only [Pi.add_apply,Pi.smul_apply,he] at e
  simpa only [Convex.combo_self (sub_add_cancel 1 s)] using e


variable [Finite ι]

/-- A vertical shear makes all ordinates distinct. There are only finitely
many slopes at which a given pair of ordinates can coincide. -/
theorem shear (hf : Function.Injective f) (hM : ∀ i, M < f i 0) :
    ∃ k : ι → E, CenterMotion M f k ∧ (∀ i, M < k i 0) ∧ Function.Injective (fun i => k i 1) := by
  let slope (p : ι × ι) := (f p.2 1 - f p.1 1) / (f p.1 0 - f p.2 0)
  obtain ⟨r,hr⟩ := (finite_range slope).exists_notMem
  let k (i : ι) : E := ![f i 0, f i 1 + r * f i 0]
  have hk (i : ι) : M < k i 0 := hM i
  have eq {i j : ι} (hx : f i 0 = f j 0) (hy : f i 1 = f j 1) : i = j := by
    apply hf
    funext d
    fin_cases d
    · exact hx
    · exact hy
  refine ⟨k,linear hM hk ?_,hk,?_⟩
  · intro s i j he
    have hx := congrFun he 0
    have hy := congrFun he 1
    change (1-s) * f i 0 + s * f i 0 = (1-s) * f j 0 + s * f j 0 at hx
    change (1-s) * f i 1 + s * (f i 1 + r * f i 0) =
      (1-s) * f j 1 + s * (f j 1 + r * f j 0) at hy
    have h : f i 0 = f j 0 := by linarith
    rw [h] at hy
    exact eq h (by linarith)
  · intro i j he
    change f i 1 + r * f i 0 = f j 1 + r * f j 0 at he
    by_cases hx : f i 0 = f j 0
    · rw [hx] at he
      exact eq hx (add_right_cancel he)
    apply (hr ⟨(i,j),?_⟩).elim
    exact (div_eq_iff (sub_ne_zero.mpr hx)).mpr (by dsimp; linarith)

theorem columns (hf : Function.Injective f) (hM : ∀ i, M < f i 0)
    (X : ι → ℝ) (hX : ∀ i, M < X i) :
    ∃ k : ι → E, CenterMotion M f k ∧ ∀ i, k i 0 = X i := by
  obtain ⟨g,hg,hm,hi⟩ := shear hf hM
  let k (i : ι) : E := ![X i,g i 1]
  have hk (i : ι) : M < k i 0 := hX i
  exact ⟨k,hg.trans (fixed_coordinate hm hk 1 hi (fun _ => rfl)),fun _ => rfl⟩

end CenterMotion

/-- The centers move through distinct columns in the given half-plane.
They remain fixed on whole neighborhoods of the initial and final times. -/
theorem smooth_center_motion [Finite ι] (hf : Function.Injective f) (hg : Function.Injective g)
    (hM : ∀ i, M < f i 0) (hN : ∀ i, M < g i 0) :
    ∃ h : ι → ℝ → E, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i t, t ≤ 1/4 → h i t = f i) ∧ (∀ i t, 3/4 ≤ t → h i t = g i) ∧
      (∀ i t, M < h i t 0) ∧ ∀ t, Function.Injective (fun i => h i t) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let X (i : ι) := M + 1 + ((e i).val : ℝ)
  have hx (i : ι) : M < X i := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) (e i).val]
  have hi : Function.Injective X := by
    intro i j h
    exact e.injective (Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel h)))
  obtain ⟨a,ha,ha'⟩ := CenterMotion.columns hf hM X hx
  obtain ⟨b,hb,hb'⟩ := CenterMotion.columns hg hN X hx
  have hm : CenterMotion M a b := by
    apply CenterMotion.fixed_coordinate (d := 0)
    · simpa only [ha'] using hx
    · simpa only [hb'] using hx
    · simpa only [ha'] using hi
    · intro i
      rw [ha',hb']
  exact (ha.trans hm).trans hb.symm

end Stability.Period.Routing.Chart

