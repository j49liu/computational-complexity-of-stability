import Stability.Section06.PeriodChartApprox
import Stability.Section06.PeriodChartFrame
import Stability.Section06.PeriodChartDisk

/-! # The polynomial chart and its affine transport

Starting with the smooth framed sections and the closed success disk,
one approximation works on all pieces. The lower speed bound holds
on a compact family of working sections avoiding the marker zeros. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Filter Topology

structure Realized (d : Success) (K : Set U) (T : Set (U × Form)) (L : Poly) where
  V : Set U
  F : U → Z
  X : Poly
  Y : Poly
  D : Poly
  H : Fin 3 → Poly
  opened : IsOpen V
  subset : K ⊆ V
  plane : ∀ x, read L x = 0 → F x .angle = 0
  clear : Cleared V F X Y D H
  up : ∀ x ∈ d.disk, 0 < vertical (eval H x)
  forward : ∀ z ∈ T, 0 < z.2 (eval H z.1)

variable {K S : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {p : U → Z} {X Y : U → ℝ} {a : Actions}

theorem realize (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (ht : IsCompact T) (hsub : ∀ z ∈ T, z.1 ∈ K)
    (hf : ∀ z ∈ T, Frame a p X Y z.1 z.2) (hd : d.disk ⊆ K)
    (hfd : ∀ x ∈ d.disk, Frame a p X Y x vertical) {ε : ℝ} (he : 0 < ε) :
    ∃ n : Realized d K T L,
      Close K ε p n.F ∧ Close K ε X (read n.X) ∧ Close K ε Y (read n.Y) := by
  let j : U → U × Form := fun x => (x,vertical)
  have ht' := ht.union (d.compact.image (show Continuous j from
    continuous_id.prodMk continuous_const))
  have hm : ∀ z ∈ T ∪ j '' d.disk, z.1 ∈ K ∧ Frame a p X Y z.1 z.2 := by
    rintro z (hz|⟨x,hx,rfl⟩)
    · exact ⟨hsub z hz,hf z hz⟩
    · exact ⟨hd hx,hfd x hx⟩
  have ho (z) (hz : z ∈ T ∪ j '' d.disk) : 0 < determinant (state p X Y z.1) z.2 := by
    obtain ⟨hw,hw'⟩ := hm z hz
    exact hw'.oriented ((h.smooth _ (hs hw)).differentiableAt one_ne_zero)
      ((hx _ hw).differentiableAt one_ne_zero) ((hy _ hw).differentiableAt one_ne_zero)
  obtain ⟨F,P,Q,D,H,V,hv,hv',h₁,h₂,h₃,hplane,hclear,hor⟩ :=
    compile h hk hs L hz hx hy ht' (fun z hz => (hm z hz).1) ho he
  exact ⟨⟨V,F,P,Q,D,H,hv,hv',hplane,hclear,
    fun x h' => (hor (j x) (Or.inr (mem_image_of_mem j h'))).2,
    fun z h' => (hor z (Or.inl h')).2⟩,h₁,h₂,h₃⟩

namespace Realized
variable (n : Realized d K T L)

def G := boost d.R d.W n.H
def g := angular n.H d.R d.W

theorem active (z : U × Form) (hz : z ∈ T) (hn : d.Q z.1 ≠ 0) :
    0 < z.2 (eval n.G z.1) ∧ eval n.G z.1 ≠ 0 := by
  have hh : 0 < z.2 (eval n.G z.1) := by
    rw [G,eval_boost,map_smul,smul_eq_mul]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hn) _) (n.forward _ hz)
  refine ⟨hh,fun h' => ?_⟩
  rw [h',map_zero] at hh
  exact lt_irrefl _ hh

theorem lower (ht : IsCompact T) (hn : ∀ z ∈ T, d.Q z.1 ≠ 0) :
    ∃ b > 0, ∀ z ∈ T, b ≤ z.2 (eval n.G z.1) := by
  rcases T.eq_empty_or_nonempty with rfl|h
  · exact ⟨1,zero_lt_one,by simp⟩
  have hc : Continuous (eval n.G) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => (read_smooth _ x).continuousAt
  have hg : Continuous (fun z : U × Form => z.2 (eval n.G z.1)) := by fun_prop
  obtain ⟨z,hz,hmin⟩ := ht.exists_isMinOn h hg.continuousOn
  exact ⟨_,(n.active _ hz (hn _ hz)).1,fun _ h' => hmin h'⟩

theorem crosses {x : U} (hr : Radial.Lift.Transport.Ray (d.Q x)) :
    0 < read n.g x ∧ 0 < vertical (eval n.G x) := d.global_up n.up x hr

theorem zero {x : U} (hq : d.Q x = 0) :
    eval n.G x = 0 ∧ read n.g x = 0 := angular_zero _ _ _ _ hq

theorem gain (x : U) :
    read n.g x = (fderiv ℝ d.Q x (eval n.G x) / d.Q x).im := angular_formula _ _ _ _

theorem transport {γ : ℝ → U} (hx : ∀ t ∈ Law.segment, γ t ∈ n.V) (c : ℝ → ℝ)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t) :
    Law.Solves (along n.F γ) (read n.X ∘ γ) (read n.Y ∘ γ) :=
  n.clear.transport d.R d.W hx c hγ

end Realized
end Stability.Period.Routing.Chart
