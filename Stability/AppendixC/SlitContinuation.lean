import Mathlib

/-! # Continuation on a punctured finite-dimensional space

On each bounded time interval assume two a priori norm estimates at the
end of every solution segment. The resulting compact annulus admits a
uniform Picard time. Pasting these segments gives solutions on arbitrary
finite intervals, and uniqueness makes their union a single trajectory.
-/

namespace Stability.Slit
open Set Filter Topology Metric ODE
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {x : E}

namespace Punctured

def Segment (f : E → E) (γ : ℝ → E) (u v : ℝ) :=
  ∀ s ∈ Icc u v, γ s ≠ 0 ∧ HasDerivAt γ (f (γ s)) s

theorem Segment.restrict {γ : ℝ → E} {u v t : ℝ} (h : Segment f γ u v)
    (ht : t ≤ v) : Segment f γ u t :=
  fun s hs => h s ⟨hs.1,hs.2.trans ht⟩

theorem Segment.continuousOn {γ : ℝ → E} {u v : ℝ} (h : Segment f γ u v) :
    ContinuousOn γ (Icc u v) :=
  fun s hs => (h s hs).2.continuousAt.continuousWithinAt

variable [FiniteDimensional ℝ E]

/-- In addition to existence, retain the ball constraint on the entire
Picard curve. The larger interval leaves room at both endpoints for
ordinary, two-sided derivatives. -/
private theorem picard_segment {u ε : ℝ} {y : E} {r L K : ℝ≥0} (hε : 0 < ε)
    (hpl : IsPicardLindelof (fun _ => f) (tmin := u-ε) (tmax := u+ε)
      ⟨u,by constructor <;> linarith⟩ y r 0 L K)
    (hr : ∀ z ∈ closedBall y (r : ℝ), z ≠ 0) :
    ∃ γ : ℝ → E, γ u = y ∧ Segment f γ u (u+ε/2) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hy : y ∈ closedBall y ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α,hα⟩ := FunSpace.exists_isFixedPt_next hpl hy
  have he : ∀ t ∈ Icc (u-ε) (u+ε),
      HasDerivWithinAt α.compProj (f (α.compProj t)) (Icc (u-ε) (u+ε)) t := by
    intro t ht
    have hp : u ∈ Icc (u-ε) (u+ε) := by constructor <;> linarith
    apply hasDerivWithinAt_picard_Icc hp hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hpl.mul_max_le)
      y ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]
  refine ⟨α.compProj,?_,?_⟩
  · change α.compProj (⟨u,by constructor <;> linarith⟩ : Icc (u-ε) (u+ε)).val = y
    rw [FunSpace.compProj_val,← hα,FunSpace.next_apply₀]
  intro t ht
  obtain ⟨hl,hu⟩ := ht
  have h₁ : u-ε < t := by linarith
  have h₂ : t < u+ε := by linarith
  exact ⟨hr _ (α.compProj_mem_closedBall hpl.mul_max_le),
    (he t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)⟩

theorem uniform_time (hf : LocallyLipschitzOn {z | z ≠ 0} f)
    {a b : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y : E) (u : ℝ), a ≤ ‖y‖ → ‖y‖ ≤ b →
      ∃ γ : ℝ → E, γ u = y ∧ Segment f γ u (u+δ) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let r : ℝ≥0 := ⟨a/2,by positivity⟩
  have hr : (r : ℝ) = a/2 := rfl
  let S : Set E := closedBall (0 : E) (b + a/2) ∩ {z | a/2 ≤ ‖z‖}
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hs : S ⊆ {z | z ≠ 0} := fun z hz => norm_pos_iff.mp ((half_pos ha).trans_le hz.2)
  obtain ⟨K,hK⟩ := (hf.mono hs).exists_lipschitzOnWith_of_compact hc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hK.continuousOn
  let L : ℝ≥0 := ⟨|B|+1,by positivity⟩
  have hL : 0 < (L : ℝ) := by change 0 < |B|+1; positivity
  let ε := (r : ℝ) / L
  have hε : 0 < ε := div_pos (half_pos ha) hL
  refine ⟨ε/2,half_pos hε,?_⟩
  intro y u hy hy'
  have hb : closedBall y (r : ℝ) ⊆ S := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,hr] at hz
    constructor
    · rw [mem_closedBall,dist_zero_right]
      linarith [norm_le_norm_sub_add z y]
    · change a/2 ≤ ‖z‖
      rw [norm_sub_rev] at hz
      linarith [norm_sub_norm_le y z]
  refine picard_segment (r := r) (K := K) (L := L) hε ?_ (fun z hz => hs (hb hz))
  apply IsPicardLindelof.of_time_independent _ (hK.mono hb)
  · simp only [add_sub_cancel_left,sub_sub_cancel,max_self,NNReal.coe_zero,sub_zero]
    exact (mul_div_cancel₀ (r : ℝ) hL.ne').le
  · intro z hz
    change ‖f z‖ ≤ |B|+1
    linarith [hB z (hb hz),le_abs_self B]

omit [FiniteDimensional ℝ E] in
theorem join {γ β : ℝ → E} {u t v : ℝ} (ht : u ≤ t) (hv : t ≤ v)
    (hγ : Segment f γ u t) (hβ : Segment f β t v) (he : β t = γ t) :
    ∃ α : ℝ → E, α u = γ u ∧ Segment f α u v := by
  let α : ℝ → E := fun s => if s ≤ t then γ s else β s
  have hl : EqOn α γ (Iic t) := fun s hs => ite_eq_left (show s ≤ t from hs)
  have hr : EqOn α β (Ici t) := by
    intro s hs
    rcases (show t ≤ s from hs).eq_or_lt with rfl | h
    · exact (hl (mem_Iic.mpr le_rfl)).trans he.symm
    exact ite_eq_right h.not_ge
  have left (s : ℝ) (hs : s ∈ Icc u t) :
      α s ≠ 0 ∧ HasDerivWithinAt α (f (α s)) (Iic t) s := by
    rw [hl (mem_Iic.mpr hs.2)]
    exact ⟨(hγ s hs).1,(hγ s hs).2.hasDerivWithinAt.congr_of_mem
      (fun _ hy => hl hy) (mem_Iic.mpr hs.2)⟩
  have right (s : ℝ) (hs : s ∈ Icc t v) :
      α s ≠ 0 ∧ HasDerivWithinAt α (f (α s)) (Ici t) s := by
    rw [hr (mem_Ici.mpr hs.1)]
    exact ⟨(hβ s hs).1,(hβ s hs).2.hasDerivWithinAt.congr_of_mem
      (fun _ hy => hr hy) (mem_Ici.mpr hs.1)⟩
  refine ⟨α,hl (mem_Iic.mpr ht),?_⟩
  intro s hs
  rcases lt_trichotomy s t with h | rfl | h
  · obtain ⟨hn,hd⟩ := left s ⟨hs.1,h.le⟩
    exact ⟨hn,hd.hasDerivAt (Iic_mem_nhds h)⟩
  · obtain ⟨hn,hd⟩ := left s ⟨ht,le_rfl⟩
    have ha := hd.union (right s ⟨le_rfl,hv⟩).2
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at ha
    exact ⟨hn,ha⟩
  · obtain ⟨hn,hd⟩ := right s ⟨h.le,hs.2⟩
    exact ⟨hn,hd.hasDerivAt (Ici_mem_nhds h)⟩

theorem finite_time (hf : LocallyLipschitzOn {z | z ≠ 0} f) (hx : x ≠ 0)
    {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 < a)
    (hb : ∀ (t : ℝ) (γ : ℝ → E), t ∈ Icc 0 T → γ 0 = x → Segment f γ 0 t →
      a ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ b) :
    ∃ γ : ℝ → E, γ 0 = x ∧ Segment f γ 0 T := by
  obtain ⟨δ,hδ,H⟩ := uniform_time (b := b) hf ha
  have hsteps (n : ℕ) :
      ∃ γ : ℝ → E, γ 0 = x ∧ Segment f γ 0 (min T (n*δ)) := by
    induction n with
    | zero =>
      obtain ⟨ε,hε,h⟩ := uniform_time (b := ‖x‖) hf (norm_pos_iff.mpr hx)
      obtain ⟨γ,hγ,h'⟩ := h x 0 le_rfl le_rfl
      exact ⟨γ,hγ,h'.restrict (by simp [hT,hε.le])⟩
    | succ n ih =>
      obtain ⟨γ,hγ,h⟩ := ih
      have h₀ : 0 ≤ min T (n*δ) := le_min hT (by positivity)
      obtain ⟨hlo,hup⟩ := hb _ _ ⟨h₀,min_le_left _ _⟩ hγ h
      obtain ⟨β,hβ,h'⟩ := H _ (min T (n*δ)) hlo hup
      obtain ⟨α,hα,hs⟩ := join h₀ (by linarith) h h' hβ
      refine ⟨α,hα.trans hγ,hs.restrict ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      rcases le_total T (n*δ) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right hδ.le)
      rw [min_eq_right h]
      exact min_le_right _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  obtain ⟨γ,hγ,h⟩ := hsteps n
  rw [min_eq_left ((div_lt_iff₀ hδ).mp hn).le] at h
  exact ⟨γ,hγ,h⟩

omit [FiniteDimensional ℝ E] in
theorem unique (hf : LocallyLipschitzOn {z | z ≠ 0} f) {γ β : ℝ → E} {t : ℝ}
    (hγ : Segment f γ 0 t) (hβ : Segment f β 0 t) (he : γ 0 = β 0) :
    EqOn γ β (Icc 0 t) := by
  let S := γ '' Icc 0 t ∪ β '' Icc 0 t
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn hγ.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hβ.continuousOn)
  have hs : S ⊆ {z | z ≠ 0} := by
    rintro _ (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · exact (hγ s hs).1
    exact (hβ s hs).1
  obtain ⟨K,hK⟩ := (hf.mono hs).exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => hK) hγ.continuousOn
    (fun s hs => (hγ s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
    (fun s hs => .inl ⟨s,Ico_subset_Icc_self hs,rfl⟩) hβ.continuousOn
    (fun s hs => (hβ s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
    (fun s hs => .inr ⟨s,Ico_subset_Icc_self hs,rfl⟩) he

end Punctured

/-- A locally Lipschitz field off the origin has a full forward solution
from x if, up to every finite horizon, its nonzero solution segments from
x stay uniformly bounded and uniformly separated from zero. -/
theorem punctured_global [FiniteDimensional ℝ E]
    (hf : LocallyLipschitzOn {z | z ≠ 0} f) (hx : x ≠ 0)
    (hb : ∀ T : ℝ, 0 < T → ∃ a b : ℝ, 0 < a ∧
      ∀ (t : ℝ) (γ : ℝ → E), t ∈ Icc 0 T → γ 0 = x →
        (∀ s ∈ Icc 0 t, γ s ≠ 0 ∧ HasDerivAt γ (f (γ s)) s) →
          a ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ b) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, 0 ≤ t → γ t ≠ 0 ∧ HasDerivAt γ (f (γ t)) t := by
  have hfinite (t : ℝ) : ∃ γ : ℝ → E, γ 0 = x ∧ Punctured.Segment f γ 0 (max t 0 + 1) := by
    have hT : 0 < max t 0 + 1 := by linarith [le_max_right t (0:ℝ)]
    obtain ⟨a,b,ha,h⟩ := hb _ hT
    exact Punctured.finite_time hf hx hT.le ha h
  choose G hG hG' using hfinite
  let γ : ℝ → E := fun t => G (max t 0) t
  have agree (t s : ℝ) (hs : s ∈ Icc 0 (max t 0 + 1)) : γ s = G t s := by
    have hm : s ≤ max (max s 0) 0 + 1 := by
      rw [max_eq_left hs.1,max_eq_left hs.1]
      linarith
    exact Punctured.unique hf ((hG' _).restrict hm) ((hG' _).restrict hs.2)
      ((hG _).trans (hG _).symm) ⟨hs.1,le_rfl⟩
  refine ⟨γ,hG _,?_⟩
  intro t ht
  have ht' : t < max t 0 + 1 := by linarith [le_max_left t (0:ℝ)]
  have he : γ =ᶠ[𝓝 t] G t := by
    rcases ht.eq_or_lt with h | h
    · subst t
      filter_upwards [Iio_mem_nhds ht'] with s hs
      rcases le_total s 0 with h | h
      · simp [γ,max_eq_right h]
      exact agree _ _ ⟨h,hs.le⟩
    filter_upwards [Ioo_mem_nhds h ht'] with s hs
    exact agree _ _ ⟨hs.1.le,hs.2.le⟩
  obtain ⟨hn,hd⟩ := hG' t t ⟨ht,ht'.le⟩
  rw [he.eq_of_nhds]
  exact ⟨hn,hd.congr_of_eventuallyEq he⟩

end Stability.Slit
