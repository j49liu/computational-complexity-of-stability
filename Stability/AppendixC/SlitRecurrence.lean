import Stability.AppendixC.SlitDetection
import Stability.AppendixC.SlitFlow

/-! # Nonconstant periodic solutions in the ambient norm -/
noncomputable section
namespace Stability.Slit.Space
open Real Set Filter Topology Plane
open scoped ComplexConjugate

variable {C : ℝ} {F : ℂ → ℂ}

def PeriodicAt (C : ℝ) (F : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ (γ : ℝ → E) (d : ℝ), ODE.Solves (field C F) (γ 0) γ ∧ 0 < d ∧
    (∃ m ∈ Ioo 0 d, γ m ≠ γ 0) ∧
    ∀ t, 0 ≤ t → γ (t+d) = γ t ∧ ‖γ t‖ < r

theorem periodic_at (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) (hne : ¬ DecayNear C F)
    (r : ℝ) (hr' : 0 < r) : PeriodicAt C F r := by
  obtain ⟨X,d,hX,hp,hb⟩ := small_cycles_of_not_decay hc hc' hf hF hr hne
    (r^2) (by positivity)
  obtain ⟨m,hm,hne'⟩ := hp.changes
  refine ⟨pack X,d,solves hX,hp.pos,⟨m,hm,fun he => hne' (congrArg Prod.fst he)⟩,
    fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hp.repeats t ht
  refine ⟨Prod.ext h₁ (Prod.ext h₂ h₃),?_⟩
  have he : ‖pack X t‖^2 < r^2 := (norm_bounds _).1.trans_lt (hb t ht)
  nlinarith [norm_nonneg (pack X t)]

theorem DecayNear_excludes (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hd : DecayNear C F) :
    ∃ r : ℝ, 0 < r ∧ ¬ PeriodicAt C F r := by
  obtain ⟨δ,hδ,hno⟩ := hd.no_periodic
  let r := √(δ/3)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  rintro ⟨γ,d,hγ,hd',⟨m,hm,hne⟩,hp⟩
  have hl := (field_contDiff C hf).locallyLipschitz
  have hx : γ 0 ≠ 0 := by
    intro he
    have ho : ODE.Solves (field C F) (γ 0) (fun _ => 0) := by
      rw [he]
      exact origin _ _
    exact hne ((hγ.unique ho hl hm.1.le).trans he.symm)
  obtain ⟨X,hX,he,_⟩ := start (K := 3) (C := C) (by norm_num) (by linarith)
    (by linarith) hf hx
  have hsol : ODE.Solves (field C F) (γ 0) (pack X) := he ▸ solves hX
  have heq := hγ.unique hsol hl
  refine hno X d hX hd' (fun t ht => ?_) (fun t ht => ?_)
  · have hn := (hp t ht).2
    have hs := pow_lt_pow_left₀ hn (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [show r = √(δ/3) from rfl,sq_sqrt (by positivity),heq ht] at hs
    change energy (pack X t) < δ
    linarith [(norm_bounds (pack X t)).2]
  have hrp := (hp t ht).1
  rw [heq (add_nonneg ht hd'.le),heq ht] at hrp
  simpa only [pack,Prod.mk.injEq] using hrp

theorem periodic_at_iff (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) :
    (∀ r : ℝ, 0 < r → PeriodicAt C F r) ↔ ¬ DecayNear C F := by
  refine ⟨?_,periodic_at hc hc' hf hF hr⟩
  intro h hd
  obtain ⟨r,hr',hn⟩ := DecayNear_excludes hc hc' hf hd
  exact hn (h r hr')

end Stability.Slit.Space
