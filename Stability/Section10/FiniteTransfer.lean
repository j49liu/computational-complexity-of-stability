import Stability.Section10.LiftGrowth

/-! # Transferring stability between raw and centered finite moments -/
noncomputable section
namespace Stability.Moments
open Plane Filter Topology

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → E} {g : H → H}

omit [NormedSpace ℝ E] [NormedSpace ℝ H] in
private theorem small {P : E → H} (hp : Continuous P) (h₀ : P 0 = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x, ‖x‖ < δ → ‖P x‖ < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := 0)) ε hε
  exact ⟨δ,hδ,fun x hx => by simpa [h₀] using h (x := x) (by simpa using hx)⟩

theorem push (P : E ≃ₜ H) (hp : P 0 = 0)
    (h : ∀ x γ, ODE.Solves f x γ → ODE.Solves g (P x) (P ∘ γ))
    (k : ∀ y η, ODE.Solves g y η → ODE.Solves f (P.symm y) (P.symm ∘ η)) :
    (ODE.LS f → ODE.LS g) ∧ (ODE.LAS f → ODE.LAS g) ∧ (ODE.GAS f → ODE.GAS g) := by
  have hq : P.symm 0 = 0 := by rw [← hp,P.symm_apply_apply]
  have hs : ODE.LS f → ODE.LS g := by
    intro hls ε hε
    obtain ⟨a,ha,he⟩ := small P.continuous hp hε
    obtain ⟨b,hb,hb'⟩ := hls a ha
    obtain ⟨δ,hδ,hd⟩ := small P.symm.continuous hq hb
    refine ⟨δ,hδ,fun y hy => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hh⟩ := hb' _ (hd y hy)
    refine ⟨⟨P ∘ γ,by simpa using h _ _ hγ⟩,fun η hη t ht => ?_⟩
    simpa using he _ (hh _ (k _ _ hη) t ht)
  have basin (y : H) : ODE.Basin f (P.symm y) → ODE.Basin g y := by
    rintro ⟨γ,hγ,ht⟩
    exact ⟨P ∘ γ,by simpa using h _ _ hγ,
      by simpa [hp] using ((P.continuous.tendsto 0).comp ht)⟩
  refine ⟨hs,?_,fun hf => ⟨hs hf.1,fun y => basin y (hf.2 _)⟩⟩
  rintro ⟨hf,a,ha,ha'⟩
  obtain ⟨b,hb,hh⟩ := small P.symm.continuous hq ha
  exact ⟨hs hf,b,hb,fun y hy => basin y (ha' _ (hh y hy))⟩

end

variable {ι : Type} [DecidableEq ι] {D : ℕ}

omit [DecidableEq ι] in
theorem graph_zero : graph D (0 : ι → ℝ) = 0 := by
  funext m
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero m.property
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)

omit [DecidableEq ι] in
theorem unpack_zero : unpack (0 : Space ι D) = 0 :=
  (unpack_zero_error (0 : ι → ℝ)).trans graph_zero

theorem pack_zero (hd : 1 ≤ D) : pack (0 : State ι D) = 0 := by
  rw [← unpack_zero,pack_unpack hd]

variable [Fintype ι]

theorem raw_iff (hd : 1 ≤ D) (L : State ι D → ι → ℝ) :
    (ODE.LS (field L) ↔ ODE.LS (diagonal L)) ∧
    (ODE.LAS (field L) ↔ ODE.LAS (diagonal L)) ∧
    (ODE.GAS (field L) ↔ ODE.GAS (diagonal L)) := by
  have a := push (f := field L) (g := diagonal L) (change hd) (pack_zero hd)
    (fun _ _ h => pack_solves hd h) (fun _ _ h => unpack_solves hd h)
  have b := push (f := diagonal L) (g := field L) (change hd).symm unpack_zero
    (fun _ _ h => unpack_solves hd h) (fun _ _ h => pack_solves hd h)
  exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,⟨a.2.2,b.2.2⟩⟩

namespace Polynomial

def evaluated (D : ℕ) (f : ι → Poly ι) (Y : State ι D) (m : Coord ι D) :=
  read Y (compile D f m)

theorem evaluated_eq (D : ℕ) (f : ι → Poly ι) :
    evaluated D f = field (value f) := funext (realizes f)

omit [DecidableEq ι] in
theorem smooth (f : ι → Poly ι) : ContDiff ℝ 1 (original f) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun x : ι → ℝ => MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (f i))
  simp only [MvPolynomial.eval₂_eq]
  fun_prop

variable {f : ι → Poly ι}

/-- The converse implications only require the degree bound. -/
theorem necessity (hd : 1 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D) :
    (ODE.LS (evaluated D f) → ODE.LS (original f)) ∧
    (ODE.LAS (evaluated D f) → ODE.LAS (original f)) ∧
    (ODE.GAS (evaluated D f) → ODE.GAS (original f)) := by
  rw [evaluated_eq]
  have h := Tracking.restriction (centered hf).restrict (smooth f).locallyLipschitz
  have g := raw_iff hd (value f)
  exact ⟨h.1 ∘ g.1.mp,h.2.1 ∘ g.2.1.mp,h.2.2 ∘ g.2.2.mp⟩

theorem local_iff (hd : 1 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D)
    (A : Tracking.Cutoff (original f) (diagonal (D := D) (value f))) :
    (ODE.LS (evaluated D f) ↔ ODE.LS (original f)) ∧
    (ODE.LAS (evaluated D f) ↔ ODE.LAS (original f)) := by
  have h := necessity hd hf
  have g := raw_iff hd (value f)
  rw [evaluated_eq] at h ⊢
  exact ⟨⟨h.1,g.1.mpr ∘ A.ls⟩,⟨h.2.1,g.2.1.mpr ∘ A.las (smooth f).locallyLipschitz⟩⟩

end Polynomial
end Stability.Moments
