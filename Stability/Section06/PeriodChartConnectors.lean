import Stability.Section06.PeriodChartRetraction
import Stability.Section06.PeriodChartRibbon

/-! # Short connectors and tracking of a smooth edge

Interpolate in the six ambient coordinates, then apply the retraction.
One tolerance works on the compact set of all edge and vertex images.
The connector strips are constructed from the two maps themselves. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Topology Filter
open Pull (Param Sq)
open Pull.Param (travel Deform)

def Fits (x y : Z) : Prop := ∀ t ∈ Picard.I, line x y t ∈ Domain

theorem fit_compact {K : Set U} {p : U → Z} (hk : IsCompact K) (hp : ContinuousOn p K)
    (hc : ∀ x ∈ K, OnCurves (p x)) (hs : ∀ x ∈ K, p x ∈ Surface) :
    ∃ δ > 0, ∀ F : U → Z, Close K δ p F → ∀ x ∈ K, Fits (p x) (F x) := by
  obtain ⟨δ,hδ,hd⟩ := (hk.image_of_continuousOn hp).exists_thickening_subset_open
    domain_open (image_subset_iff.mpr fun x hx => domain_mem (hc _ hx) (hs _ hx))
  refine ⟨δ,hδ,fun F hf x hx t ht => ?_⟩
  apply hd
  have hh := hf x hx
  rw [Prod.dist_eq,max_lt_iff] at hh
  have he : dist (F x) (p x) < δ := by rw [dist_comm]; exact hh.1
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p x,mem_image_of_mem p hx,?_⟩
  rw [dist_eq_norm,line,show (1-t) • p x+t • F x-p x = t • (F x-p x) by
    rw [sub_smul,one_smul,smul_sub]; abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by rwa [dist_eq_norm] at he)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coords (f : E → Z) : Param E :=
  ⟨fun x => f x .angle,fun x => f x .base,fun x => f x .radius₁,
    fun x => f x .ordinate₁,fun x => f x .radius₂,fun x => f x .ordinate₂⟩

theorem coords_valid {f : E → Z} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hc : OnCurves (f x)) (hs : f x ∈ Surface) : (coords f).Valid 2 x := by
  have h := contDiffAt_pi.mp hf
  exact ⟨h _,h _,h _,h _,h _,h _,hs,
    by simpa only [coords,Pull.k,div_one] using hc.1,hc.2⟩

def short (z w : Z) := coords (restore ∘ line z w)

theorem Fits.path {z w : Z} (h : Fits z w) : (short z w).path := by
  intro t ht
  have hm := h t ht
  refine (coords_valid ((restore_smooth hm).comp t (f:=line z w) (by unfold line; fun_prop))
    (restore_curves hm) hm.1).weaken (by norm_num)

def band (p q : ℝ → Z) : Param Sq :=
  coords (fun s => restore (line (p s.1) (q s.1) s.2))

variable {p q : ℝ → Z}

theorem band_strip (hp : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 p t)
    (hq : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 q t)
    (hf : ∀ t ∈ Picard.I, Fits (p t) (q t)) : (band p q).strip := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  have hm := hf s hs t ht
  have h₀ := hp s hs
  have h₁ := hq s hs
  refine coords_valid ((restore_smooth hm).comp (s,t)
    (f:=fun z : Sq => line (p z.1) (q z.1) z.2) ?_) (restore_curves hm) hm.1
  unfold line
  fun_prop

theorem connector_ribbon
    (hp : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 p t)
    (hq : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 q t)
    (hc : ∀ t ∈ Picard.I, OnCurves (p t) ∧ p t ∈ Surface)
    (hd : ∀ t ∈ Picard.I, OnCurves (q t) ∧ q t ∈ Surface)
    (hf : ∀ t ∈ Picard.I, Fits (p t) (q t)) :
    Ribbon [short (p 0) (q 0)] [short (p 1) (q 1)] [coords p] [coords q] := by
  have hh := band_strip hp hq hf
  have h₀ := (Pull.Param.Chain.one hh).boundaries
  have he : Pull.Param.Same ((band p q).track 0) (coords p) := by
    constructor <;> intro t ht <;>
      simp [band,Pull.Param.track,Pull.Param.comp,coords,restore_fixed (hc t ht).1]
  have he' : Pull.Param.Same ((band p q).track 1) (coords q) := by
    constructor <;> intro t ht <;>
      simp [band,Pull.Param.track,Pull.Param.comp,coords,restore_fixed (hd t ht).1]
  have hm : (coords p).path := fun t ht =>
    (coords_valid (hp _ ht) (hc _ ht).1 (hc _ ht).2).weaken (by norm_num)
  have hm' : (coords q).path := fun t ht =>
    (coords_valid (hq _ ht) (hd _ ht).1 (hd _ ht).2).weaken (by norm_num)
  exact (Ribbon.one (.one hh)).deform (.grid (.refl _)) (.grid (.refl _))
    (.grid (.equal h₀.1 hm he)) (.grid (.equal h₀.2 hm' he'))

end Stability.Period.Routing.Chart
