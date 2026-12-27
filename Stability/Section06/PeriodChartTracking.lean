import Stability.Section06.PeriodChartConnectors

/-! # Actual transport equals prescribed transport in recovered coordinates

The recovered response uses one short connector per point. The
comparison does not require an assumed deformation between the
prescribed path and the polynomial trajectory. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Topology Filter
open Pull (Param System)
open Pull.Param (travel Homotopic)

def undo (z w : Z) (u : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if h : Fits z w then (Pull.Param.regular h.path).affine.choose.undo u else u

theorem Fits.undo_iff {z w : Z} (h : Fits z w) (u v : ℝ × ℝ) :
    travel [short z w] u v ↔ u = undo z w v := by
  let B := (Pull.Param.regular h.path).affine.choose
  have he : Law.Carries ((short z w).law 1) u v ↔ v = B.act u :=
    (Pull.Param.regular h.path).affine.choose_spec _ _
  simp only [undo,h,↓reduceDIte,Pull.Param.travel_cons]
  change (∃ x, Law.Carries _ u x ∧ v = x) ↔ u = B.undo v
  rw [exists_eq_right',he]
  exact ⟨fun hv => by rw [hv,B.left],fun hu => by rw [hu,B.right]⟩

namespace Realized

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    (n : Realized d K T L) (p : U → Z)

def recovered (x : U) := undo (p x) (n.F x) (n.response x)

structure Tracks : Prop where
  fit : ∀ x ∈ K, Fits (p x) (n.F x)
  curves : ∀ x ∈ K, OnCurves (p x)
  surface : ∀ x ∈ K, p x ∈ Surface
  smooth : ∀ x ∈ K, ContDiffAt ℝ 2 p x

structure Arc (γ : ℝ → U) : Prop where
  inside : ∀ t ∈ Picard.I, γ t ∈ K
  smooth : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 γ t
  orbit : ∃ c : ℝ → ℝ, ∀ t ∈ Picard.I, HasDerivAt γ (c t • eval n.G (γ t)) t

variable {n p} {γ : ℝ → U}

theorem Tracks.readback (h : n.Tracks p) (a : Actions) {x : U} (hx : x ∈ K) :
    n.Reads a [short (p x) (n.F x)] x (a.decode (n.recovered p x)) := by
  rw [Reads,a.code_decode,(h.fit x hx).undo_iff]
  rfl

theorem Tracks.path (h : n.Tracks p) (ha : n.Arc γ) : (coords (p ∘ γ)).path := by
  intro t ht
  have hx := ha.inside t ht
  exact (coords_valid ((h.smooth _ hx).comp t (ha.smooth _ ht))
    (h.curves _ hx) (h.surface _ hx)).weaken (by norm_num)

theorem Tracks.exact (h : n.Tracks p) (ha : n.Arc γ) :
    Law.Carries ((coords (p ∘ γ)).law 1)
      (n.recovered p (γ 0)) (n.recovered p (γ 1)) := by
  have hx (t) (ht : t ∈ Picard.I) := n.subset (ha.inside t ht)
  have hr := connector_ribbon (p:=p ∘ γ) (q:=n.F ∘ γ)
    (fun t ht => (h.smooth _ (ha.inside t ht)).comp t (ha.smooth t ht))
    (fun t ht => (n.clear.valid.two (hx t ht)).comp t (ha.smooth t ht))
    (fun t ht => ⟨h.curves _ (ha.inside t ht),h.surface _ (ha.inside t ht)⟩)
    (fun t ht => ⟨n.clear.valid.curves _ (hx t ht),n.clear.valid.surface _ (hx t ht)⟩)
    (fun t ht => h.fit _ (ha.inside t ht))
  have hr' (t) (ht : t ∈ Picard.I) :
      travel [short ((p ∘ γ) t) ((n.F ∘ γ) t)] (n.recovered p (γ t)) (n.response (γ t)) :=
    ((h.fit _ (ha.inside t ht)).undo_iff _ _).mpr rfl
  obtain ⟨c,hc⟩ := ha.orbit
  have hh := (hr.transfer (hr' 0 (left_mem_Icc.mpr zero_le_one))
    (hr' 1 (right_mem_Icc.mpr zero_le_one))).mpr (n.travel_trace hx c hc)
  obtain ⟨z,hz,he⟩ := hh
  change n.recovered p (γ 1) = z at he
  rwa [he]

theorem Tracks.frozen (h : n.Tracks p) (ha : n.Arc γ)
    (hp : ∀ t ∈ Picard.I, p (γ t) = p (γ 0)) :
    n.recovered p (γ 0) = n.recovered p (γ 1) := by
  have H : Pull.Param.Still (coords (p ∘ γ)) := by
    intro t ht
    simp [coords,hp t ht]
  have hf : Law.Regular ((coords (p ∘ γ)).law 1) := Pull.Param.regular (h.path ha)
  have hv : ∀ x, Law.Carries ((coords (p ∘ γ)).law 1) x x := by
    intro x
    refine ⟨fun _ => x.1,fun _ => x.2,rfl,rfl,fun t ht => ?_⟩
    have he := H.zero (h.path ha) ht
    let A := (coords (p ∘ γ)).law 1 t
    have hm : Pull.mat A = 0 := he
    have h₀ : A.a = 0 := congrArg (fun M : Pull.Mat => M 0 0) hm
    have h₁ : A.b = 0 := congrArg (fun M : Pull.Mat => M 0 1) hm
    have h₂ : A.c = 0 := congrArg (fun M : Pull.Mat => M 1 0) hm
    have h₃ : A.p = 0 := congrArg (fun M : Pull.Mat => M 0 2) hm
    have h₄ : A.q = 0 := congrArg (fun M : Pull.Mat => M 1 2) hm
    change HasDerivAt _ (A.row₁ _ _) _ ∧ HasDerivAt _ (A.row₂ _ _) _
    simp [Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,h₀,h₁,h₂,h₃,h₄,hasDerivAt_const]
  obtain ⟨_,he⟩ := hf.affine
  exact ((he _ _).mp (hv _)).trans ((he _ _).mp (h.exact ha)).symm

theorem Tracks.symbol (h : n.Tracks p) (ha : n.Arc γ)
    {r q : ℝ} (s : System r q) (i : Loop) (τ : ℝ → ℝ)
    (hτ : ∀ t ∈ Picard.I, ContDiffAt ℝ 1 τ t) (ht : MapsTo τ Picard.I Picard.I)
    (h₀ : τ 0 = 0) (h₁ : τ 1 = 1)
    (he : Pull.Param.Same (coords (p ∘ γ)) ((s.paths i).comp τ)) :
    n.recovered p (γ 1) = s.actions.step (n.recovered p (γ 0)) i := by
  have hp := (s.based i).path
  have hq : ((s.paths i).comp τ).path := fun t h' => (hp _ (ht h')).comp (hτ t h')
  have hh := h.exact ha
  rw [Pull.congr_carries (he.law (h.path ha) hq)] at hh
  let x := n.recovered p (γ 0)
  obtain ⟨u,v,hu,hv,hf⟩ := (Pull.Param.regular hp).exists_solution x.1 x.2
  have hc := Pull.Param.reparam hp hf (fun t h' => (hτ t h').differentiableAt_one) ht
  rw [h₀,h₁,hu,hv,Prod.mk.eta] at hc
  obtain ⟨_,he'⟩ := (Pull.Param.regular hq).affine
  exact (((he' _ _).mp hh).trans ((he' _ _).mp hc).symm).trans
    ((s.realizes i _ _).mp ⟨u,v,Prod.ext hu hv,rfl,hf⟩)

end Realized
end Stability.Period.Routing.Chart
