import Stability.Section11.GaussianProgram
import Stability.Section11.GaussianLipschitz
import Stability.Section11.Nonzero

/-! # Which promises pass to the Gaussian Taylor program?

The Gaussian is strictly positive. A bounded original trajectory therefore
gives a bounded trajectory of the new field, and continuation gives
existence at every forward time. We use the Euclidean radius for the
growth estimates and all iterated real derivatives for the finite jet. -/
noncomputable section
namespace Stability.Gaussian
open Plane Pad Power LocalFlow
open scoped ContDiff
variable {n d e : ℕ} {F : Space n → Space n}

def ZeroJet (k : ℕ) (G : Space n → Space n) : Prop :=
  ∀ j ≤ k, iteratedFDeriv ℝ j G 0 = 0

theorem smooth_list (l : Poly.Table n) : ContDiff ℝ ∞ (Poly.eval l) := by
  induction l with
  | nil => exact contDiff_const
  | cons p l ih =>
    change ContDiff ℝ ∞ (fun x => monomial x p.1 • Power.read p.2 + Poly.eval l x)
    refine ContDiff.add ?_ ih
    unfold monomial
    fun_prop

theorem jet {k : ℕ} (hf : ContDiff ℝ ∞ F) (h : ZeroJet k F) :
    ZeroJet k (Damping.damp F) := by
  have hw : ContDiff ℝ ∞ (Damping.weight (n := n)) := by
    unfold Damping.weight Endpoint.squared
    fun_prop
  intro j hj
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDeriv_smul_le hw hf 0 (n := j) (by simp)).trans_eq ?_
  exact Finset.sum_eq_zero (fun i _ => by rw [h (j-i) (by omega),norm_zero,mul_zero])

def BoundedImages (G : Space n → Space n) : Prop :=
  ∀ R : ℝ, ∃ B : ℝ, ∀ x, radius x ≤ R →
    (∃ γ, ODE.Solves G x γ) ∧ ∀ γ, ODE.Solves G x γ → ∀ t, 0 ≤ t → radius (γ t) ≤ B

theorem bounded_images (hf : ContDiff ℝ 1 F) (hz : F 0 = 0) (h : BoundedImages F) :
    BoundedImages (Damping.damp F) := by
  have hg : LocallyLipschitz (Damping.damp F) :=
    (Damping.smooth.smul hf).locallyLipschitz
  have hg₀ := (Damping.zero (F := F) 0).mpr hz
  have hr := (speed_change hf.locallyLipschitz hz hg hg₀ Damping.smooth.continuous
    Damping.pos (fun _ => rfl)).1.backward
  have ha := realizes_lip hf.locallyLipschitz hz
  have hb := realizes_lip hg hg₀
  let g := evolution_lip hg hg₀
  intro R
  obtain ⟨B,hB⟩ := h R
  refine ⟨B,?_⟩
  intro x hx
  obtain ⟨γ,hγ⟩ := (hB x hx).1
  have he (t : ℝ) (ht : 0 ≤ t) (hl : g.live x t) : radius (g.run x t) ≤ B := by
    obtain ⟨s,hs,_,he⟩ := hr x t ht hl
    change radius ((evolution_lip hg hg₀).run x t) ≤ _
    rw [← he,(ha.maximal x γ hγ s hs).2]
    exact (hB x hx).2 γ hγ s hs
  have hall := g.continuation x B (fun t ht hl => (Damping.bound _).trans (he _ ht hl))
  refine ⟨⟨_,hb.solve x hall⟩,fun y hy t ht => ?_⟩
  rw [← (hb.maximal x y hy t ht).2]
  exact he _ ht (hall t ht)

/-- The decoder index is independent of the input degree, the jet
order and the requested growth factor. -/
structure Transfer (F : Space n → Space n) (i : ℕ) : Prop where
  accepts : Accepts i (Damping.damp F)
  nonpoly : ¬ PolynomialField (Damping.damp F)
  control : Controlled (Damping.damp F)
  jet : ∀ k, ZeroJet k F → ZeroJet k (Damping.damp F)
  images : BoundedImages F → BoundedImages (Damping.damp F)
  growth : ∀ K, Restricted K F → Restricted K (Damping.damp F)
  ls : ODE.LS (Damping.damp F) ↔ ODE.LS F
  las : ODE.LAS (Damping.damp F) ↔ ODE.LAS F
  gas : ODE.GAS (Damping.damp F) ↔ ODE.GAS F

theorem transfer (n : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ d e, Poly.Domain n d e →
      Transfer (Poly.field n e) (f e) := by
  obtain ⟨f,hf,h⟩ := compile n
  refine ⟨f,hf,?_⟩
  intro d e hd
  have hs := (Endpoint.Code.realization (Poly.decode n e)).smooth
  obtain ⟨hl,ha,hg⟩ := Damping.list_stability (n := n) (e := e) hd.1
  exact ⟨h e hd.1,Damping.not_polynomial (Damping.coordinates _) hd.1 (Poly.nonzero hd),
    list_control _,fun _ => jet (smooth_list _),bounded_images hs hd.1,
    fun _ => Damping.restricted hs,hl,ha,hg⟩

end Stability.Gaussian
