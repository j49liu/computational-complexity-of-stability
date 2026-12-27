import Stability.Section06.PeriodTubeFrame

/-! # Transverse frames for regular arcs in three dimensions -/

noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

open Matrix

variable {T : Set ℝ} {γ u v : ℝ → U} {s : ℝ}

/-- The union of the lines through the tangent vectors is the image of a
two-dimensional parameter domain. Its complement is dense in space. -/
theorem dense_transverse_directions
    (hd : ∀ t ∈ T, DifferentiableAt ℝ u t) :
    _root_.Dense {p : U | ∀ t ∈ T, ∀ r : ℝ, r • u t ≠ p} := by
  let f (z : ℝ × ℝ) := z.2 • u z.1
  have hf : DifferentiableOn ℝ f (T ×ˢ (univ : Set ℝ)) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact differentiableAt_snd.smul ((hd z.1 hz.1).comp z differentiableAt_fst)
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ U := by
    simp [U,Point,Module.finrank_prod]
  have h := hf.dense_compl_image_of_dimH_lt_finrank
    ((dimH_mono (subset_univ _)).trans_lt (by
      rw [Real.dimH_univ_eq_finrank]
      exact Nat.cast_lt.mpr hdim))
  apply h.mono
  exact fun p hp t ht r he => hp ⟨(t,r),⟨ht,mem_univ _⟩,he⟩

theorem smooth_cross {n : ℕ∞ω}
    (hu : ContDiffAt ℝ n u s) (hv : ContDiffAt ℝ n v s) :
    ContDiffAt ℝ n (fun t => u t ⨯₃ v t) s := by
  have hu' := contDiffAt_pi.mp hu
  have hv' := contDiffAt_pi.mp hv
  apply contDiffAt_pi.mpr
  intro i
  simp_rw [cross_apply]
  fin_cases i
  · exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
  · exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
  · exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))

theorem arc_tangent_smooth (h : ContDiffAt ℝ ∞ γ s) :
    ContDiffAt ℝ ∞ (deriv γ) s :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem frame_det_pos {a b : U} (h : a ⨯₃ b ≠ 0) :
    0 < Matrix.det ![a,b,a ⨯₃ b] := by
  rw [← triple_product_eq_det,← triple_product_permutation]
  exact lt_of_le_of_ne (by
    unfold dotProduct
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

theorem oriented_frame {a p : U} (ha : a ≠ 0) (hp : ∀ r : ℝ, r • a ≠ p) :
    0 < Matrix.det ![a,a ⨯₃ p,a ⨯₃ (a ⨯₃ p)] := by
  have h : a ⨯₃ p ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' ha).mpr hp)
  apply frame_det_pos
  rw [crossProduct_ne_zero_iff_linearIndependent,LinearIndependent.pair_iff' ha]
  intro r he
  apply h
  apply dotProduct_self_eq_zero.mp
  calc
    (a ⨯₃ p) ⬝ᵥ (a ⨯₃ p) = (r • a) ⬝ᵥ (a ⨯₃ p) := by rw [he]
    _ = 0 := by rw [smul_dotProduct,dot_self_cross,smul_zero]


/-- The transverse vectors are perpendicular to the tangent and to one
another. Their order agrees with the ambient orientation. -/
structure NormalFrame (γ u v : ℝ → U) (T : Set ℝ) : Prop where
  first : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ u t
  second : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ v t
  normal : ∀ t ∈ T, deriv γ t ⬝ᵥ u t = 0 ∧ deriv γ t ⬝ᵥ v t = 0 ∧ u t ⬝ᵥ v t = 0
  positive : ∀ t ∈ T, 0 < Matrix.det ![deriv γ t,u t,v t]

theorem NormalFrame.independent (h : NormalFrame γ u v T) (hs : s ∈ T) :
    LinearIndependent ℝ ![deriv γ s,u s,v s] :=
  Matrix.linearIndependent_rows_of_det_ne_zero (h.positive s hs).ne'

theorem regular_arc_frame (h : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ γ t)
    (hr : ∀ t ∈ T, deriv γ t ≠ 0) : ∃ u v, NormalFrame γ u v T := by
  have hd : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ (deriv γ) t :=
    h.mono fun _ ht => arc_tangent_smooth ht
  obtain ⟨p,hp⟩ := (dense_transverse_directions (T := T) (u := deriv γ)
    (fun t ht => (hd.self_of_nhdsSet t ht).differentiableAt (by simp))).nonempty
  let u (t : ℝ) := deriv γ t ⨯₃ p
  let v (t : ℝ) := deriv γ t ⨯₃ u t
  have hu : ∀ᶠ t in 𝓝ˢ T, ContDiffAt ℝ ∞ u t :=
    hd.mono fun _ ht => smooth_cross ht (contDiffAt_const (c := p))
  refine ⟨u,v,hu,?_,?_,fun t ht => oriented_frame (hr t ht) (hp t ht)⟩
  · filter_upwards [hd,hu] with t ht hu'
    exact smooth_cross ht hu'
  · exact fun t _ => ⟨dot_self_cross _ _,dot_self_cross _ _,dot_cross_self _ _⟩

/-- Supplied regular arcs suffice when no transverse end frames are prescribed. -/
theorem regular_arc_charts {ι : Type*} [Finite ι] {a : ι → ℝ → U} {B : ι → Set U}
    (ha : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (a i) t)
    (hr : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, deriv (a i) t ≠ 0)
    (hi : ∀ i, InjOn (a i) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (a i '' Icc (0:ℝ) 1) (a j '' Icc (0:ℝ) 1))
    (hB : ∀ i, IsClosed (B i)) (havoid : ∀ i, Disjoint (a i '' Icc (0:ℝ) 1) (B i)) :
    ∃ (u v : ι → ℝ → U) (ε : ℝ), 0 < ε ∧
      (∀ i, NormalFrame (a i) (u i) (v i) (Icc (0:ℝ) 1)) ∧
      Nonempty (TubeCharts (fun i => framedTube (a i) (u i) (v i)) B ε) := by
  choose u v h using fun i => regular_arc_frame (ha i) (hr i)
  obtain ⟨ε,hε,he⟩ := framed_tube_charts ha (fun i => (h i).first)
    (fun i => (h i).second) (fun i _ ht => (h i).independent ht) hi hd hB havoid
  exact ⟨u,v,ε,hε,h,he⟩

end Stability.Period.Routing.Chart

