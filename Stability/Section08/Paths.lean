import Stability.Section08.Direction

/-! # Existence and dissipation for the auxiliary sphere equations -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

theorem assemble {v : ℝ → Base k} (h : Orbit D P v)
    (a b : ℝ) (hs : energy (v 0) + a^2 + b^2 = 1) :
    ∃ q, Path D P q ∧ (∀ t, (q t).1 = v t) ∧ (q 0).2 = (a,b) ∧
      (0 < alpha (v 0) → b ≠ 0 →
        Tendsto (fun t => ∫ s in (0:ℝ)..t, output D (v s)) atTop atTop →
        Tendsto (fun t => (q t).2.1^2) atTop (𝓝 0)) := by
  obtain ⟨ξ,η,hξ,hη,dξ,dη,hc,hl⟩ := budget_exists (α := alpha (v 0)) h.output_cont a b
  refine ⟨fun t => (v t,ξ t,η t),⟨fun t => ?_,fun t => ?_⟩,fun _ => rfl,Prod.ext hξ hη,hl⟩
  · dsimp [mass]
    rw [add_assoc,hc,h.energy_eq,← add_assoc,hs]
  · simp only [tangent,h.alpha_eq]
    exact (h t).prodMk ((dξ t).prodMk (dη t))

theorem path_exists (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (hx : mass x = 1) :
    ∃ q, Path D P q ∧ q 0 = x := by
  obtain ⟨v,h,hv⟩ := orbit_exists D P (parts hx).1
  obtain ⟨q,hq,h₁,h₂,_⟩ := assemble h x.2.1 x.2.2 (by rw [hv]; exact hx)
  exact ⟨q,hq,Prod.ext ((h₁ 0).trans hv) h₂⟩

theorem bound_of_integral (h : Path D P q) (j : Fin k) (t : ℝ) (ht : 0 ≤ t)
    (hi : MeasureTheory.Integrable (fun s => output D (q s).1)) :
    growth D j q t ≤ ∫ s, output D (q s).1 := by
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    ((h.rate_cont j).intervalIntegrable _ _) (h.base.output_cont.intervalIntegrable _ _)
    (fun s _ => rate_le (h.unit s) D j)
  rw [intervalIntegral.integral_of_le ht (f := fun s => output D (q s).1)] at hmono
  exact hmono.trans (MeasureTheory.setIntegral_le_integral hi
    (Eventually.of_forall fun s => output_nonneg D (q s).1))

theorem bounded (hd : 1 ≤ D) (hp : P.totalDegree ≤ D)
    (hb : ∃ N : ℕ, ∀ m, gridValue P m = 0 → m j ≤ N) :
    BoundedGrowth D P j := by
  let : Nonempty (Fin k) := ⟨j⟩
  obtain ⟨C,_,hC⟩ := uniform_bound hd hp
  obtain ⟨N,hN⟩ := hb
  refine ⟨max C (N+1),fun q h t ht => ?_⟩
  rcases hC _ h.base (parts (h.unit 0)).1 with ⟨ha,m,hm,hp'⟩ | ⟨hi,hu⟩
  · refine le_max_of_le_right ?_
    rw [h.identity ha j t]
    have hu : (m j : ℝ) ≤ N := by exact_mod_cast hN m hm
    have hd' := (abs_lt.mp (hp' j)).1
    have hl : 0 ≤ freq (q 0).1 j := div_nonneg (X_nonneg _ _) ha.le
    have hle : freq (q 0).1 j ≤ N + 1 := by linarith
    have hη : (q t).2.2^2 - (q 0).2.2^2 ≤ 1 := by
      linarith [(parts (h.unit t)).2.2,sq_nonneg (q 0).2.2]
    nlinarith
  exact le_max_of_le_left ((bound_of_integral h j t ht hi).trans hu)

end Direction
end Stability.Uniform
