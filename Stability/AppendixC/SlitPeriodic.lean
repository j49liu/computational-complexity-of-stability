import Stability.AppendixC.SlitReturn
import Stability.AppendixC.SlitUnique
import Stability.AppendixC.SlitRegular

/-! # Periodic orbits in physical time

A full turn in the argument of z produces a return in auxiliary time.
We transfer the two distinguished times by the inverse clock and use
physical uniqueness to establish periodicity at every forward time. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns

variable {p q C d : ℝ} {F : ℂ → ℂ} {X : Path}

structure Cycle (X : Path) (d : ℝ) : Prop extends Returns X d where
  repeats : ∀ t, 0 ≤ t → X.z (t+d) = X.z t ∧ X.Y (t+d) = X.Y t ∧ X.T (t+d) = X.T t

theorem Returns.reparam (h : Returns X d) {σ : ℝ ≃o ℝ} (hσ : σ 0 = 0) :
    Returns (X.run σ) (σ.symm d) := by
  have h₀ : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ.symm
  obtain ⟨m,hm,hne⟩ := h.changes
  refine ⟨h₀ ▸ σ.symm.strictMono h.pos,?_,?_,?_,σ.symm m,
    ⟨h₀ ▸ σ.symm.strictMono hm.1,σ.symm.strictMono hm.2⟩,?_⟩
  · simpa only [Path.run,Function.comp_apply,OrderIso.apply_symm_apply,hσ] using h.z
  · simpa only [Path.run,Function.comp_apply,OrderIso.apply_symm_apply,hσ] using h.Y
  · simpa only [Path.run,Function.comp_apply,OrderIso.apply_symm_apply,hσ] using h.T
  simpa only [Path.run,Function.comp_apply,OrderIso.apply_symm_apply,hσ] using hne

theorem Physical.translate (h : Physical C F X) (hd : 0 ≤ d) :
    Physical C F (X.run (fun t => d+t)) :=
  ⟨fun _ ht => h.pos _ (add_nonneg hd ht),
   fun _ ht => translate_deriv (h.z _ (add_nonneg hd ht)),
   fun _ ht => translate_deriv (h.Y _ (add_nonneg hd ht)),
   fun _ ht => translate_deriv (h.T _ (add_nonneg hd ht))⟩

theorem Physical.cycle (h : Physical C F X) (hf : Differentiable ℂ F)
    (hr : Returns X d) : Cycle X d := by
  have hl := Space.local_lip (G := Space.field C F) (fun _ hx => (Space.regular C hf hx).2)
  have hu := Space.unique_of_lip hl (h.translate hr.pos.le) h
    (by simpa [Path.run] using hr.z)
    (by simpa [Path.run] using hr.Y)
    (by simpa [Path.run] using hr.T)
  refine ⟨hr,fun t ht => ?_⟩
  rw [add_comm t d]
  exact hu t ht

theorem periodic (hex : Forward C F) (h : Small p q) (hp : rotation p = 1)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) (hj : jump p q F = 0)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hC : 2*(1+(10*q)^2) < C*(1-q)) :
    ∃ (X : Path) (d : ℝ), Physical C F X ∧ X.p 0 = p ∧ Cycle X d ∧
      ∀ t, 0 ≤ t → X.s t ∈ Icc (q^4) (4*q^4) := by
  obtain ⟨X,d,hX,he,hr,hb⟩ := auxiliary_return hex h hp hf hF hj hc hC
  have hc' : 0 < C := by
    rcases hc.1.eq_or_lt with he|hl
    · rw [← he,zero_mul] at hC
      nlinarith [sq_nonneg (10*q)]
    exact hl
  obtain ⟨σ,hσ,hY,_,_⟩ := hX.physical (K := 3) (by norm_num) hc' (by linarith [hc.2])
  have h₀ : (X.run σ).p 0 = p := by
    change X.p (σ 0) = p
    rwa [hσ]
  exact ⟨_,_,hY,h₀,hY.cycle hf (hr.reparam hσ),fun t ht => hb _ (hσ ▸ σ.monotone ht)⟩

end Stability.Slit
