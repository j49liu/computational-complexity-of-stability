import Stability.Section06.PeriodRationalPaths
import Stability.Section06.PeriodChartContinuity

/-! # Rational approximation and polynomial realization of the oriented rows -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Filter Topology

variable {K S : Set U} {p : U → Z} {X Y : U → ℝ} {T : Set (U × Form)}

theorem compile (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (L : Poly) (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (ht : IsCompact T) (hsub : ∀ z ∈ T, z.1 ∈ K)
    (ho : ∀ z ∈ T, 0 < determinant (state p X Y z.1) z.2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (F : U → Z) (P Q D : Poly) (H : Fin 3 → Poly) (V : Set U),
      IsOpen V ∧ K ⊆ V ∧
      Close K ε p F ∧ Close K ε X (read P) ∧ Close K ε Y (read Q) ∧
      (∀ x, read L x = 0 → F x .angle = 0) ∧
      Cleared V F P Q D H ∧
      ∀ z ∈ T, 0 < determinant (state F (read P) (read Q) z.1) z.2 ∧
        0 < z.2 (eval H z.1) := by
  obtain ⟨δ,hδ,hgood⟩ := orientation ht hsub (fun x h' => h.smooth x (hs h')) hx hy
    (fun x h' => h.curves x (hs h')) (fun x h' => h.surface x (hs h')) ho
  have hd := lt_min he hδ
  obtain ⟨F,d,R,V,hv,hk',hf,hplane,hq⟩ := rational_paths h hk hs L hz hd
  obtain ⟨P,hP⟩ := approximate_scalar hk X hx _ hd
  obtain ⟨Q,hQ⟩ := approximate_scalar hk Y hy _ hd
  obtain ⟨D,H,hH⟩ := (Valid.of_quotients hv d R hq).clear_field P Q
  refine ⟨F,P,Q,D,H,V,hv,hk',fun x h' => (lt_min_iff.mp (hf x h')).1,
    fun x h' => (lt_min_iff.mp (hP x h')).1,fun x h' => (lt_min_iff.mp (hQ x h')).1,
    hplane,hH,fun z h' => ?_⟩
  have hd' := hgood F (read P) (read Q) (fun x hx => (lt_min_iff.mp (hf x hx)).2)
    (fun x hx => (lt_min_iff.mp (hP x hx)).2)
    (fun x hx => (lt_min_iff.mp (hQ x hx)).2) z h'
  refine ⟨hd',?_⟩
  have hm := hk' (hsub z h')
  rw [hH.oriented hm]
  exact mul_pos (sq_pos_of_ne_zero (hH.denominator _ hm)) hd'

end Stability.Period.Routing.Chart
