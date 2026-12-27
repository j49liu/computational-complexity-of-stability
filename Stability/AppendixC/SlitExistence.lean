import Stability.AppendixC.SlitFinite
import Stability.AppendixC.SlitRegular
import Stability.AppendixC.SlitUnique

/-! Global forward dynamics for the slit construction. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space

theorem unique {C : ℝ} {F : ℂ → ℂ}
    (hf : Differentiable ℂ F) :
    ∀ {X Y : Path}, Physical C F X → Physical C F Y →
      X.z 0 = Y.z 0 → X.Y 0 = Y.Y 0 → X.T 0 = Y.T 0 →
      ∀ t, 0 ≤ t → X.z t = Y.z t ∧ X.Y t = Y.Y t ∧ X.T t = Y.T t :=
  unique_of_lip (local_lip (fun _ hx => (regular C hf hx).2))

theorem unique_aux {C : ℝ} {F : ℂ → ℂ}
    (hf : Differentiable ℂ F) :
    ∀ {X Y : Path}, Orbit C F X → Orbit C F Y →
      X.z 0 = Y.z 0 → X.Y 0 = Y.Y 0 → X.T 0 = Y.T 0 →
      ∀ t, 0 ≤ t → X.z t = Y.z t ∧ X.Y t = Y.Y t ∧ X.T t = Y.T t :=
  unique_aux_of_lip (local_lip (fun _ hx => (regular C hf hx).1))

variable {C K : ℝ} {F : ℂ → ℂ}

theorem exists_aux (hc : 0 < C) (hf : Differentiable ℂ F)
    (z Y : ℂ) (T : ℝ) (h : 0 < ‖z‖^2 + (‖Y‖^2 + T^2)) :
    ∃ X : Path, Orbit C F X ∧ X.z 0 = z ∧ X.Y 0 = Y ∧ X.T 0 = T := by
  have hx : (z,Y,T) ≠ (0:E) := pos.mp h
  have hl := local_lip (fun _ hx => (regular C hf hx).1)
  obtain ⟨γ,h₀,hγ⟩ := punctured_global hl hx (fun t _ => annulus hx hc t)
  exact ⟨unpack γ,⟨fun t ht => pos.mpr (hγ t ht).1,fun t ht => (hγ t ht).2.fst,
    fun t ht => (hγ t ht).2.snd.fst, fun t ht => (hγ t ht).2.snd.snd⟩,
    congrArg Prod.fst h₀, congrArg (fun x : E => x.2.1) h₀,
    congrArg (fun x : E => x.2.2) h₀⟩


theorem exists_physical (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) (z Y : ℂ) (T : ℝ) (h : 0 < ‖z‖^2 + (‖Y‖^2 + T^2)) :
    ∃ X : Path, Physical C F X ∧ X.z 0 = z ∧ X.Y 0 = Y ∧ X.T 0 = T ∧
      ∀ t, 0 ≤ t → X.s t ≤ K^2 * X.s 0 := by
  obtain ⟨X,hX,hz,hy,ht⟩ := exists_aux hc hf z Y T h
  obtain ⟨τ,h₀,hp,hb,_⟩ := hX.physical hk hc hu
  have hs : (X.run τ).s 0 = X.s 0 := by simp [Path.run,Path.s,Path.L,Path.A,h₀]
  exact ⟨X.run τ,hp,by simpa [Path.run,h₀],by simpa [Path.run,h₀],
    by simpa [Path.run,h₀],by rw [hs]; exact hb⟩

end Space
end Stability.Slit
