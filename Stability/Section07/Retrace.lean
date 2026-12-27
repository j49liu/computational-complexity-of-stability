import Stability.Section07.Upward

/-! A signed clock suffices for a complete chart orbit. Local
uniqueness on each compact interval remains valid when the clock
stalls or runs backwards. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)

theorem unique {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → X} (hg : ContDiff ℝ 1 G)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) {u v : ℝ → X}
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (du : ∀ t, 0 < t → HasDerivAt u (c t • G (u t)) t)
    (dv : ∀ t, 0 < t → HasDerivAt v (c t • G (v t)) t)
    (h₀ : u 0 = v 0) : EqOn u v (Ici 0) := by
  intro T hT
  let S := u '' Icc 0 T ∪ v '' Icc 0 T
  have hs : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (hu.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn (hv.mono Icc_subset_Ici_self))
  have hcs := (isCompact_Icc.image_of_continuousOn
    (hc.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self))).prod hs
  have hF : ContDiff ℝ 1 (fun z : ℝ × X => z.1 • G z.2) :=
    contDiff_fst.smul (hg.comp contDiff_snd)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcs
    hF.locallyLipschitz.locallyLipschitzOn
  have lip (t : ℝ) (ht : t ∈ Ico 0 T) : LipschitzOnWith K (fun x => c t • G x) S := by
    intro x hx y hy
    have H : c t ∈ c '' Icc 0 T := ⟨t,Ico_subset_Icc_self ht,rfl⟩
    simpa [Prod.edist_eq] using hK (x := (c t,x)) ⟨H,hx⟩ (y := (c t,y)) ⟨H,hy⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => c t • G x)
    (s := fun _ => S) lip (hu.mono Icc_subset_Ici_self)
    (fun _ ht => (endpoint hu du (hc.smul (hg.continuous.comp_continuousOn hu)) ht.1).mono
      (Ici_subset_Ici.mpr ht.1))
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) (hv.mono Icc_subset_Ici_self)
    (fun _ ht => (endpoint hv dv (hc.smul (hg.continuous.comp_continuousOn hv)) ht.1).mono
      (Ici_subset_Ici.mpr ht.1))
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) h₀ (right_mem_Icc.mpr hT)

def elapsed := time (I.speed O)

variable (h : I.Compiled P) (ha : 0 < a)

include ha in
theorem elapsed_cont : Continuous (I.elapsed O) := cont (I.speed_cont O ha)

include h ha

theorem retrace {v : ℝ → U} (hv : ∀ r, HasDerivAt v (I.vector a (v r)) r)
    (h₀ : O.v 0 = v 0) : EqOn O.v (v ∘ I.elapsed O) (Ici 0) := by
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  refine unique (I.vector_smooth a) (I.speed_cont O ha) O.path
    (hc.comp (I.elapsed_cont O ha)).continuousOn (I.direction O h ha)
    (fun t ht => ?_) (by simp [elapsed,h₀])
  exact (hv _).scomp _ (clock_at (I.speed_cont O ha) ht.le)

theorem lift_turn {v : ℝ → U} {θ φ : ℝ → ℝ} {z : ℝ}
    (hv : ∀ r, HasDerivAt v (I.vector a (v r)) r) (h₀ : O.v 0 = v 0)
    (hθ : ∀ r, HasDerivAt θ (I.change a (v r)) r)
    (hf : O.Turn z φ) (hz : θ 0 = z) : EqOn φ (θ ∘ I.elapsed O) (Ici 0) := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hθ t).continuousAt
  intro t ht
  have he := same (f := fun s => φ s - θ (I.elapsed O s))
    (hf.2.1.sub (hc.comp (I.elapsed_cont O ha)).continuousOn) (fun s hs => by
      have hd := (hθ (I.elapsed O s)).scomp s (clock_at (I.speed_cont O ha) hs.le)
      have hh := I.turn O h ha hf s hs
      rw [I.retrace O h ha hv h₀ hs.le] at hh
      simpa [Function.comp_def,smul_eq_mul,elapsed] using! hh.fun_sub hd) ht
  simpa [elapsed,hf.1,hz,sub_eq_zero,Function.comp_def] using he

end Inspection
end Stability.Radial.Lift
