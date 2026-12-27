import Stability.Section06.PeriodRegularData

/-! # Uniform first-order control of the reconstructed curves

The admissible set is open in the space of ten free variables.
Rational reconstruction induces a continuous map on first jets there.
On a compact set a single error tolerance on the free functions and
their first derivatives controls all six reconstructed functions and
their first derivatives, including at the cuts. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology

theorem reconstruct_smooth {x : Data} (h : Admissible x) :
    ContDiffAt ℝ 1 reconstruct x := by
  have he := regular_reconstruction (d := id) (K := {x | Admissible x})
    Regular.coord (fun _ hx => hx)
  exact contDiffAt_pi.mpr (fun i => (he i).smooth h)

theorem Sep.near {x : Data} {a b : Data → ℝ} (h : Sep (a x) (b x))
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    ∀ᶠ y in 𝓝 x, Sep (a y) (b y) :=
  continuousAt_const.eventually_lt ((ha.pow 2).add (hb.pow 2)) h

theorem Admissible.near {x : Data} (h : Admissible x) : ∀ᶠ y in 𝓝 x, Admissible y := by
  obtain ⟨hq,hj,_⟩ := regular_factors (d := id) (K := {x | Admissible x})
    Regular.coord (fun _ hx => hx)
  have hp : Continuous plus := by unfold plus; fun_prop
  have hm : Continuous minus := by unfold minus; fun_prop
  have hc : Continuous cut := hp.mul hm
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have ha : ContinuousAt (fun w : Data => w .H) x := (continuous_apply _).continuousAt
  have he : ∀ᶠ y in 𝓝 x, Sep ((y .rp)^2) ((y .rm)^2) :=
    Sep.near (a := fun y => (y .rp)^2) (b := fun y => (y .rm)^2) h.hF (((continuous_apply _).pow 2).continuousAt) (((continuous_apply _).pow 2).continuousAt)
  have hd : ∀ᶠ y in 𝓝 x, Sep ((y .qp)^2) ((y .qm)^2) :=
    Sep.near (a := fun y => (y .qp)^2) (b := fun y => (y .qm)^2) h.hG (((continuous_apply _).pow 2).continuousAt) (((continuous_apply _).pow 2).continuousAt)
  filter_upwards [he,hd,Sep.near h.ratio hp.continuousAt hm.continuousAt,
    Sep.near h.ratiosG hc.continuousAt hg.continuousAt,
    Sep.near (a := fun y => (F y)^2) (b := fun y => (G y)^2)
      h.coords (hf.pow 2).continuousAt (hg.pow 2).continuousAt,
    Sep.near (a := fun y => (F y)^2*(G y)^2) (b := cut)
      h.split ((hf.pow 2).mul (hg.pow 2)).continuousAt hc.continuousAt,
    ha.eventually_ne h.hH, (hq.smooth h).continuousAt.eventually_ne h.hQ,
    (hj.smooth h).continuousAt.eventually_ne h.hJ] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem compact_transfer {E F : Type} [MetricSpace E] [MetricSpace F]
    {K : Set E} {A : E → Prop} {g : E → F} (hk : IsCompact K)
    (ha : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, A y) (hc : ∀ x ∈ K, ContinuousAt g x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist x y < δ → A y ∧ dist (g x) (g y) < ε := by
  let P := {p : E × E | A p.2 ∧ dist (g p.1) (g p.2) < ε}
  have hi : (fun x => (x,x)) '' K ⊆ interior P := by
    rintro _ ⟨x,hx,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have h₁ : ContinuousAt (fun p : E × E => g p.1) (x,x) :=
      (hc x hx).comp (x := (x,x)) (f := Prod.fst) continuousAt_fst
    have h₂ : ContinuousAt (fun p : E × E => g p.2) (x,x) :=
      (hc x hx).comp (x := (x,x)) (f := Prod.snd) continuousAt_snd
    exact ((continuousAt_snd (p := (x,x))).eventually (ha x hx)).and
      ((h₁.dist h₂).eventually_lt continuousAt_const (by simp [he]))
  obtain ⟨δ,hδ,ht⟩ := (hk.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
    isOpen_interior hi
  refine ⟨δ,hδ,fun x hx y hy => ?_⟩
  have h : (x,y) ∈ P := interior_subset (ht (Metric.mem_thickening_iff.mpr
    ⟨(x,x),⟨x,hx,rfl⟩,by simpa [Prod.dist_eq,dist_comm] using hy⟩))
  exact h

variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

abbrev Jet (ι : Type) [Fintype ι] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (Point ι →L[ℝ] E)

def jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point ι → E)
    (x : Point ι) : Jet ι E := (f x,fderiv ℝ f x)

def transfer (z : Jet ι Data) : Jet ι (Point Output) :=
  (reconstruct z.1,(fderiv ℝ reconstruct z.1).comp z.2)

theorem transfer_cont {z : Jet ι Data} (h : Admissible z.1) : ContinuousAt transfer z := by
  have hs := reconstruct_smooth h
  exact (hs.continuousAt.comp (x := z) (f := Prod.fst) continuousAt_fst).prodMk_nhds
    (((hs.continuousAt_fderiv one_ne_zero).comp (x := z) (f := Prod.fst)
      continuousAt_fst).clm_comp continuousAt_snd)

theorem jet_eq {f : Point ι → Data} {x : Point ι} (h : Admissible (f x))
    (hd : DifferentiableAt ℝ f x) :
    jet (reconstruct ∘ f) x = transfer (jet f x) := by
  rw [jet,fderiv_comp x ((reconstruct_smooth h).differentiableAt one_ne_zero) hd]
  rfl

def Close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set (Point ι)) (ε : ℝ) (f g : Point ι → E) :=
  ∀ x ∈ K, dist (jet f x) (jet g x) < ε

theorem uniform_reconstruction {f : Point ι → Data} (hk : IsCompact K)
    (ha : ∀ x ∈ K, Admissible (f x)) (hc : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ g : Point ι → Data, (∀ i, Regular K (fun x => g x i)) →
      Close K δ f g →
      (∀ i, Regular K (fun w => reconstruct (g w) i)) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, Admissible (g y) ∧ OnCurves (reconstruct (g y))) ∧
      Close K ε (reconstruct ∘ f) (reconstruct ∘ g) := by
  have hj : ContinuousOn (jet f) K := by
    intro x hx
    have hh : ContinuousAt (jet f) x := (hc x hx).continuousAt.prodMk_nhds
      ((hc x hx).continuousAt_fderiv one_ne_zero)
    exact hh.continuousWithinAt
  have hh : ∀ z ∈ jet f '' K, Admissible z.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact ha x hx
  obtain ⟨δ,hδ,h⟩ := compact_transfer (A := fun z : Jet ι Data => Admissible z.1)
    (g := transfer) (hk.image_of_continuousOn hj)
    (fun z hz => continuousAt_fst.eventually (hh z hz).near)
    (fun z hz => transfer_cont (hh z hz)) he
  refine ⟨δ,hδ,?_⟩
  intro g hg hd
  have hs (x) (hx : x ∈ K) := h (jet f x) (mem_image_of_mem _ hx) (jet g x) (hd x hx)
  have hm (x) (hx : x ∈ K) : Admissible (g x) := (hs x hx).1
  have hn (x) (hx : x ∈ K) : ContDiffAt ℝ 1 g x :=
    contDiffAt_pi.mpr fun i => (hg i).smooth hx
  refine ⟨regular_reconstruction hg hm,?_,?_⟩
  · intro x hx
    exact ((hn x hx).continuousAt.eventually (hm x hx).near).mono fun _ h' => ⟨h',h'.curves⟩
  intro x hx
  rw [jet_eq (ha x hx) ((hc x hx).differentiableAt one_ne_zero),
    jet_eq (hm x hx) ((hn x hx).differentiableAt one_ne_zero)]
  exact (hs x hx).2

end Stability.Period.Routing
