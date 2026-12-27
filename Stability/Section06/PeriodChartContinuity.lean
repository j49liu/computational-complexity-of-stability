import Stability.Section06.PeriodChartField

/-! # Preserving orientation on a compact family of chart covectors -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Extension Set Filter Topology

set_option maxHeartbeats 1500000 in
theorem residual_cont {s : State} (hc : OnCurves s.1.1) (hs : s.1.1 ∈ Surface) (v : U) :
    ContinuousAt (fun p : State => residual p v) s := by
  change 0 < (s.1.1 .base)^2 + (s.1.1 .angle)^4 at hs
  have ha := A_ne hc.1 hs
  have hb := A_ne hc.2 hs
  unfold A at ha hb
  simp only [residual,law,Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,force₂,force,second,first,H,beta,A]
  fun_prop (disch := first | exact ha | exact hb | exact hs.ne' | norm_num)

theorem determinant_cont {p : State × Form} (hc : OnCurves p.1.1.1)
    (hs : p.1.1.1 ∈ Surface) :
    ContinuousAt (fun s : State × Form => determinant s.1 s.2) p := by
  have h (i : Fin 3) := (residual_cont hc hs (Pi.single i 1)).comp
    (x:=p) (f:=Prod.fst) continuousAt_fst
  have h₁ (i : Fin 3) : ContinuousAt (fun s : State × Form => row (omega₁ s.1) i) p := (h i).fst
  have h₂ (i : Fin 3) : ContinuousAt (fun s : State × Form => row (omega₂ s.1) i) p := (h i).snd
  have h₀ (i : Fin 3) : ContinuousAt (fun s : State × Form => row s.2 i) p := by
    unfold row
    fun_prop
  unfold determinant
  fun_prop

variable {K : Set U} {p : U → Z} {X Y : U → ℝ}

theorem state_cont {x : U} (hp : ContDiffAt ℝ 1 p x)
    (hx : ContDiffAt ℝ 1 X x) (hy : ContDiffAt ℝ 1 Y x) :
    ContinuousAt (state p X Y) x :=
  (hp.continuousAt.prodMk_nhds (hp.continuousAt_fderiv one_ne_zero)).prodMk_nhds
    ((hx.continuousAt.prodMk_nhds (hx.continuousAt_fderiv one_ne_zero)).prodMk_nhds
      (hy.continuousAt.prodMk_nhds (hy.continuousAt_fderiv one_ne_zero)))

/-- A point may carry several covectors, e.g. in a collar between
two pieces. The tolerance works for all of them at once. -/
theorem orientation {T : Set (U × Form)} (ht : IsCompact T)
    (hk : ∀ z ∈ T, z.1 ∈ K)
    (hp : ∀ x ∈ K, ContDiffAt ℝ 1 p x)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (hc : ∀ x ∈ K, OnCurves (p x)) (hs : ∀ x ∈ K, p x ∈ Surface)
    (ho : ∀ z ∈ T, 0 < determinant (state p X Y z.1) z.2) :
    ∃ δ > 0, ∀ (q : U → Z) (V W : U → ℝ),
      Close K δ p q → Close K δ X V → Close K δ Y W →
      ∀ z ∈ T, 0 < determinant (state q V W z.1) z.2 := by
  let f : U × Form → State × Form := fun z => (state p X Y z.1,z.2)
  let g : State × Form → ℝ := fun z => determinant z.1 z.2
  have hf : ContinuousOn f T := by
    intro z hz
    have h := hk z hz
    apply ContinuousAt.continuousWithinAt
    exact (((state_cont (hp _ h) (hx _ h) (hy _ h)).comp (x:=z) (f:=Prod.fst)
      continuousAt_fst).prodMk_nhds continuousAt_snd)
  have hg : ∀ w ∈ f '' T, ContinuousAt g w := by
    rintro _ ⟨z,hz,rfl⟩
    exact determinant_cont (hc _ (hk z hz)) (hs _ (hk z hz))
  have he : ∀ w ∈ f '' T, ∀ᶠ y in 𝓝 w, 0 < g y := by
    rintro _ ⟨z,hz,rfl⟩
    exact continuousAt_const.eventually_lt (hg _ (mem_image_of_mem f hz)) (ho z hz)
  obtain ⟨δ,hδ,h⟩ := compact_transfer (ht.image_of_continuousOn hf) he hg zero_lt_one
  refine ⟨δ,hδ,fun q V W hq hv hw z hz => ?_⟩
  refine (h _ (mem_image_of_mem f hz) (state q V W z.1,z.2) ?_).1
  have h' := hk z hz
  simpa only [f,state,Prod.dist_eq,dist_self,max_lt_iff] using
    And.intro (And.intro (hq _ h') (And.intro (hv _ h') (hw _ h'))) hδ

end Stability.Period.Routing.Chart
