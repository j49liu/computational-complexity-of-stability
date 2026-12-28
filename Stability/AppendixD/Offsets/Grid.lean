import Stability.AppendixD.Offsets.Moment
import Stability.AppendixD.Clock.Moments

/-! The concrete interlaced grid realizes both prescribed harmonic
moments. One integer weight bound serves all inputs and both harmonics. -/
noncomputable section
namespace Stability.Isolation.Offsets.Plan
open Real Clock Clock.Grid Set

theorem grid_weight_bound (m : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ t, |weight m (10^6) t| ≤ B := by
  obtain ⟨b,hb,h⟩ := weight_bounded m (by norm_num : (0:ℝ) < 10^6)
  obtain ⟨B,hB⟩ := exists_nat_gt b
  have h₀ : 0 < B := by exact_mod_cast (hb.trans hB)
  refine ⟨B,h₀,fun t => ?_⟩
  obtain ⟨n,⟨hl,hr⟩,-⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  have ht : t+n • (2*π) ∈ Icc (0:ℝ) (2*π) := ⟨hl,by simpa using hr.le⟩
  rw [← (weight_periodic m (10^6)).zsmul n t]
  exact (h _ ht).trans hB.le

variable {f g : Test} (p : Plan f g) {s k : ℝ} {e : ℕ}

/-- The moment estimate in Appendix D with the specified numerical
concentration and explicit error dependence on the index. -/
theorem grid_moment (hs : 0 < s) (hc : s ≤ p.cutoff e) (hk : k = 1 ∨ k = 2)
    {B : ℕ} (hb : ∀ t, |weight p.m (10^6) t| ≤ B) :
    ‖moment (weight p.m (10^6)) (p.clock hs hc).primitive k -
      (↑(8*π*s^M p.L):ℂ) * H f g k e s * coeff (10^6) k‖ ≤
      p.momentBound B e * s^(M p.L+4) :=
  p.moment_bound hs hc hk (weight_continuous _ (by norm_num))
    (fun t _ => hb t) (positive_moment (by norm_num) k) (negative_moment (by norm_num) k)

/-- No arc integral or regularity assumptions remain. -/
theorem prescribed :
    ∃ B : ℕ, 1 ≤ B ∧ (∀ t, |weight p.m (10^6) t| ≤ B) ∧
      Primrec (p.momentBound B) ∧
      ∀ e s (hs : 0 < s) (hc : s ≤ p.cutoff e) k, k = 1 ∨ k = 2 →
        ‖moment (weight p.m (10^6)) (p.clock hs hc).primitive k -
          (↑(8*π*s^M p.L):ℂ) * H f g k e s * coeff (10^6) k‖ ≤
            p.momentBound B e * s^(M p.L+4) := by
  obtain ⟨B,hB,hb⟩ := grid_weight_bound p.m
  exact ⟨B,hB,hb,p.momentBound_prim B,fun _ _ hs hc _ hk => p.grid_moment hs hc hk hb⟩

end Stability.Isolation.Offsets.Plan
