import Stability.Section06.PeriodTubePullChart
import Stability.Section06.PeriodChartVertex
import Stability.Section06.PeriodChartWalk

/-! A local parametrization of a nominal tube by a single clock suffices
for conservation of its corrected code. The clock can stop or reverse.
Only the initial transverse response needs to be injective. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E code)
open scoped ContDiff

variable {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z}
    {ι : Box → U} {e : Box → E} {z : Box} {A : Box → E → ℝ × ℝ}

/-- The reference path and its responses use the same local clock.
The response for each fixed code solves the two affine equations. -/
def LocalMotion (ι : Box → U) (p : U → Z) (A : Box → E → ℝ × ℝ) (z : Box) : Prop :=
  ∃ (τ : Box → ℝ) (q : ℝ → Z) (B : ℝ → E → ℝ × ℝ),
    (coords q).path ∧ Function.Injective (B 0) ∧
    (∀ a, Law.Solves ((coords q).law 1) (fun t => (B t a).1) (fun t => (B t a).2)) ∧
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 τ w ∧ τ w ∈ Picard.I ∧ p (ι w) = q (τ w) ∧ A w = B (τ w)

private theorem injective_at {q : ℝ → Z} {B : ℝ → E → ℝ × ℝ} {s : ℝ}
    (hp : (coords q).path) (hi : Function.Injective (B 0))
    (hs : ∀ a, Law.Solves ((coords q).law 1) (fun t => (B t a).1) (fun t => (B t a).2))
    (ht : s ∈ Picard.I) : Function.Injective (B s) := by
  let τ := fun t : ℝ => t*s
  have hm : MapsTo τ Picard.I Picard.I := fun t hu =>
    ⟨mul_nonneg hu.1 ht.1,(mul_le_of_le_one_right hu.1 ht.2).trans hu.2⟩
  have hd (t : ℝ) : ContDiffAt ℝ 1 τ t := by unfold τ; fun_prop
  have hq : ((coords q).comp τ).path := fun t hu => (hp _ (hm hu)).comp (hd t)
  obtain ⟨U,hU⟩ := (Pull.Param.regular hq).affine
  have he (a : E) : B s a = U.act (B 0 a) := by
    apply (hU _ _).mp
    simpa [τ] using Pull.Param.reparam hp (hs a) (fun t _ => (hd t).differentiableAt_one) hm
  exact fun a b h => hi (U.left.injective ((he a).symm.trans (h.trans (he b))))

/-- Flatten both ends of a scaled arc to obtain the smoothness needed
for the comparison of the nominal and polynomial trajectories. -/
private theorem scaled_arc {γ : ℝ → U} {c : ℝ} (hm : MapsTo γ Picard.I K)
    (hg : ∀ t ∈ Picard.I, HasDerivAt γ (c • eval n.G (γ t)) t) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ f 1 = 1 ∧ MapsTo f Picard.I Picard.I ∧
      ContDiff ℝ 1 f ∧ n.Arc (γ ∘ f) := by
  let f := fun t : ℝ => Real.sin (Real.pi/2*t)^2
  have hf (s) : f s ∈ Picard.I := ⟨sq_nonneg _,Real.sin_sq_le_one _⟩
  have hs : ContDiff ℝ (1+1 : WithTop ℕ∞) f := by unfold f; fun_prop
  have hd (t) : HasDerivAt (γ ∘ f) ((deriv f t*c) • eval n.G ((γ ∘ f) t)) t := by
    rw [← smul_smul]
    exact (hg _ (hf t)).scomp t (hs.differentiable (by norm_num) t).hasDerivAt
  have hc := smooth_orbit isOpen_univ (hs.deriv'.mul contDiff_const).contDiffOn (fun t _ => hd t)
  exact ⟨f,by simp [f],by simp [f,Real.sin_pi_div_two],fun t _ => hf t,hs.of_le (by norm_num),
    fun t _ => hm (hf t),fun t _ => hc.contDiffAt (by simp),_,fun t _ => hd t⟩

theorem LocalMotion.conserved (h : LocalMotion ι p A z) (hn : n.Tracks p)
    (hr : ∀ᶠ w in 𝓝 z, ι w ∈ K ∧ n.recovered p (ι w) = A w (code e w.1 w.2)) :
    Conserved ι (eval n.G) e z := by
  obtain ⟨τ,q,B,hq,hi,hs,hl⟩ := h
  refine ⟨_,hl.and hr,?_⟩
  intro β c _ hm hβ _ hγ
  obtain ⟨f,h₀,h₁,hf,hf',ha⟩ := scaled_arc (γ := ι ∘ β) (fun t ht => (hm ht).2.1) hγ
  let σ := τ ∘ β ∘ f
  have hσ (t) (ht : t ∈ Picard.I) : ContDiffAt ℝ 1 σ t :=
    (hm (hf ht)).1.1.comp t ((hβ _ (hf ht)).comp t hf'.contDiffAt)
  have hb : MapsTo σ Picard.I Picard.I := fun _ ht => (hm (hf ht)).1.2.1
  have hpath : ((coords q).comp σ).path :=
    fun t ht => (hq _ (hb ht)).comp (hσ t ht)
  have he : Pull.Param.Same (coords (p ∘ (ι ∘ β) ∘ f)) ((coords q).comp σ) := by
    constructor <;> intro t ht <;> simp only [coords,Pull.Param.comp,Function.comp_apply,
      (hm (hf ht)).1.2.2.1,σ]
  have ht := hn.exact ha
  rw [Pull.congr_carries (he.law (hn.path ha) hpath)] at ht
  let a := fun t : ℝ => code e (β t).1 (β t).2
  have hread (t) (h : t ∈ Picard.I) :
      n.recovered p (((ι ∘ β) ∘ f) t) = B (σ t) (a (f t)) := by
    rw [Function.comp_apply,Function.comp_apply,(hm (hf h)).2.2,(hm (hf h)).1.2.2.2]
    rfl
  have zero : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
  have one : (1:ℝ) ∈ Picard.I := right_mem_Icc.mpr zero_le_one
  rw [hread 0 zero,hread 1 one,h₀,h₁] at ht
  have hm' : Law.Carries (((coords q).comp σ).law 1) (B (σ 0) (a 0)) (B (σ 1) (a 0)) :=
    Pull.Param.reparam hq (hs (a 0)) (fun t ht => (hσ t ht).differentiableAt_one) hb
  obtain ⟨_,hc⟩ := (Pull.Param.regular hpath).affine
  exact injective_at hq hi hs (hb one) (((hc _ _).mp hm').trans ((hc _ _).mp ht).symm)

end Stability.Period.Routing.Chart.Tube
