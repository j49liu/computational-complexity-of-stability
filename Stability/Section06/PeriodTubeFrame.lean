import Stability.Section06.PeriodThinTubeChart

/-! # Thin tubes along framed center arcs -/

noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

def framedTube (γ u v : ℝ → U) (z : Box) : U :=
  γ z.1 + z.2 0 • u z.1 + z.2 1 • v z.1

variable {γ u v : ℝ → U} {n : ℕ∞ω} {s : ℝ}

@[simp] theorem framedTube_axis (γ u v : ℝ → U) (s : ℝ) :
    framedTube γ u v (s,0) = γ s := by simp [framedTube]

theorem framedTube_image_axis (γ u v : ℝ → U) :
    framedTube γ u v '' axis = γ '' Icc (0:ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    change x = 0 at hx
    subst x
    exact ⟨s,hs,(framedTube_axis _ _ _ _).symm⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨(s,0),⟨hs,rfl⟩,framedTube_axis _ _ _ _⟩

theorem framedTube_smooth {z : Box}
    (hγ : ContDiffAt ℝ n γ z.1) (hu : ContDiffAt ℝ n u z.1) (hv : ContDiffAt ℝ n v z.1) :
    ContDiffAt ℝ n (framedTube γ u v) z := by
  have ht (i : Fin 2) : ContDiffAt ℝ n (fun z : Box => z.2 i) z :=
    (contDiffAt_apply ℝ ℝ i z.2).comp z contDiffAt_snd
  exact ((hγ.comp z contDiffAt_fst).add ((ht 0).fun_smul (hu.comp z contDiffAt_fst))).add
    ((ht 1).fun_smul (hv.comp z contDiffAt_fst))

/-- Along the center arc only the tangent and frame values enter the derivative. -/
theorem framedTube_fderiv_axis (hγ : DifferentiableAt ℝ γ s)
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) (w : Box) :
    fderiv ℝ (framedTube γ u v) (s,0) w =
      w.1 • deriv γ s + w.2 0 • u s + w.2 1 • v s := by
  have h₁ := hγ.hasDerivAt.hasFDerivAt.comp (f := Prod.fst) (s,(0:E)) hasFDerivAt_fst
  have h₂ := hu.hasFDerivAt.comp (f := Prod.fst) (s,(0:E)) hasFDerivAt_fst
  have h₃ := hv.hasFDerivAt.comp (f := Prod.fst) (s,(0:E)) hasFDerivAt_fst
  have hp (i : Fin 2) := (hasFDerivAt_apply (𝕜 := ℝ) i (0:E)).comp (f := Prod.snd) (s,(0:E)) hasFDerivAt_snd
  have h := (h₁.fun_add ((hp 0).fun_smul h₂)).fun_add ((hp 1).fun_smul h₃)
  exact (congrArg (fun L : Box →L[ℝ] U => L w) h.fderiv).trans (by simp)

theorem frame_invertible {L : Box →L[ℝ] U} {a b c : U}
    (hf : ∀ w : Box, L w = w.1 • a + w.2 0 • b + w.2 1 • c)
    (hi : LinearIndependent ℝ ![a,b,c]) : L.IsInvertible := by
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨t,x⟩ hx
    rw [hf] at hx
    have hz := Fintype.linearIndependent_iff.mp hi ![t,x 0,x 1] (by
      rw [Fin.sum_univ_three]
      exact hx)
    refine Prod.ext (hz 0) ?_
    change x = 0
    funext i
    fin_cases i
    · exact hz 1
    · exact hz 2
  have dim : Module.finrank ℝ Box = Module.finrank ℝ U := by
    simp [Box,E,U,Point,Module.finrank_prod]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) dim).mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj),rfl⟩

theorem framedTube_regular (hγ : DifferentiableAt ℝ γ s)
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s)
    (hi : LinearIndependent ℝ ![deriv γ s,u s,v s]) :
    (fderiv ℝ (framedTube γ u v) (s,0)).IsInvertible :=
  frame_invertible (framedTube_fderiv_axis hγ hu hv) hi


variable {ι : Type*} [Finite ι] {a b c : ι → ℝ → U} {B : ι → Set U}

/-- Independent transverse frames along the compact arcs give the charts
with one uniform thickness, including the extra room at both ends. -/
theorem framed_tube_charts
    (ha : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (a i) t)
    (hb : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (b i) t)
    (hc : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (c i) t)
    (hr : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, LinearIndependent ℝ ![deriv (a i) t,b i t,c i t])
    (hi : ∀ i, InjOn (a i) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (a i '' Icc (0:ℝ) 1) (a j '' Icc (0:ℝ) 1))
    (hB : ∀ i, IsClosed (B i)) (havoid : ∀ i, Disjoint (a i '' Icc (0:ℝ) 1) (B i)) :
    ∃ ε > 0, Nonempty (TubeCharts (fun i => framedTube (a i) (b i) (c i)) B ε) := by
  refine thin_tube_charts ?_ ?_ ?_ ?_ hB ?_
  · intro i
    have ht : Tendsto Prod.fst (𝓝ˢ axis) (𝓝ˢ (Icc (0:ℝ) 1)) :=
      continuous_fst.tendsto_nhdsSet (fun _ h => h.1)
    filter_upwards [ht.eventually (ha i),ht.eventually (hb i),ht.eventually (hc i)]
      with z hz hu hv
    exact framedTube_smooth hz hu hv
  · intro i t ht
    exact framedTube_regular (((ha i).self_of_nhdsSet t ht).differentiableAt (by simp))
      (((hb i).self_of_nhdsSet t ht).differentiableAt (by simp))
      (((hc i).self_of_nhdsSet t ht).differentiableAt (by simp)) (hr i t ht)
  · simpa using hi
  · simpa only [framedTube_image_axis] using hd
  · simpa only [framedTube_image_axis] using havoid

theorem framed_tube_charts_of_contDiff
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hr : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, LinearIndependent ℝ ![deriv (a i) t,b i t,c i t])
    (hi : ∀ i, InjOn (a i) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (a i '' Icc (0:ℝ) 1) (a j '' Icc (0:ℝ) 1))
    (hB : ∀ i, IsClosed (B i)) (havoid : ∀ i, Disjoint (a i '' Icc (0:ℝ) 1) (B i)) :
    ∃ ε > 0, Nonempty (TubeCharts (fun i => framedTube (a i) (b i) (c i)) B ε) :=
  framed_tube_charts (fun i => .of_forall fun _ => (ha i).contDiffAt)
    (fun i => .of_forall fun _ => (hb i).contDiffAt)
    (fun i => .of_forall fun _ => (hc i).contDiffAt) hr hi hd hB havoid

end Stability.Period.Routing.Chart

