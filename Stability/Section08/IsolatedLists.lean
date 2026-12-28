import Stability.Section08.IsolatedCubic
import Stability.Section08.IsolatedPower

/-! # Printing the isolated homogeneous source

The tensor coordinate set is fixed before choosing the degree.
Multiplication by the j-th power of the squared norm gives degree
3 + 2j without changing the zero set or Lyapunov stability. -/

noncomputable section
namespace Stability.Uniform.Tensor
open Plane Pad Power
open scoped ContDiff

variable {n k : ℕ}

private theorem sq_pow_pos (j : ℕ) (x : State n k) (hx : x ≠ 0) : 0 < sq x ^ j :=
  pow_pos (lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hx) 2) (norm_le_sq x)) _

private theorem lip {F : ℕ → State n k → State n k}
    (hf : ∀ i, RatForm (fun e x => F e x i)) (e : ℕ) : LocallyLipschitz (F e) := by
  have hdiff : ContDiff ℝ ∞ (F e) := contDiff_pi.mpr fun i => (hf i).smooth e
  exact (hdiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz

/-- One physical dimension works for every odd degree from three on. -/
theorem isolated_lists :
    ∃ m : ℕ, ∀ j : ℕ, ∃ i : ℕ → ℕ, Primrec i ∧ ∀ e,
      Poly.Domain m (3+2*j) (i e) ∧ Homogeneous (3+2*j) (Poly.field m (i e)) ∧
      (∀ x, Poly.field m (i e) x = 0 ↔ x = 0) ∧
      (ODE.LS (Poly.field m (i e)) ↔ Index.FiniteSection e) := by
  obtain ⟨n,k,hn,G,hmove⟩ := isolated_source
  have hc : 2 ≤ Fintype.card (Axis n k) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card (Axis n k) = m+2 :=
    ⟨Fintype.card (Axis n k)-2,by omega⟩
  let a := (Fintype.equivFinOfCardEq hm).symm
  obtain ⟨d,hd,hD⟩ := G.damp
  let f (e : ℕ) := G.field e (d e)
  have hf (i : Axis n k) : RatForm (fun e x => f e x i) := G.field_form hd i
  refine ⟨m,fun j => ?_⟩
  let g (e : ℕ) (x : State n k) := (sq x)^j • f e x
  have hw := (RatForm.squares (f := fun _ (x : State n k) => x) RatForm.coord).pow j
  have hg (i : Axis n k) : RatForm (fun e x => g e x i) := hw.mul (hf i)
  obtain ⟨i,_,hi,_,hs⟩ := lists a (F := g) (U := fun _ _ => 0) hg RatForm.zero
  refine ⟨i,hi,fun e => ?_⟩
  obtain ⟨H⟩ := hD e
  have he := (hs e).1
  have hz : ∀ x, f e x = 0 ↔ x = 0 := H.unique (hmove e)
  have hgz (x : State n k) : g e x = 0 ↔ x = 0 := by
    by_cases hx : x = 0
    · simp [g,hx,(hz 0).mpr rfl]
    unfold g
    rw [smul_eq_zero,or_iff_right (sq_pow_pos j x hx).ne',hz]
  have h₁ : Homogeneous (3+2*j) (g e) := by
    intro c x
    unfold g f
    rw [sq_scale,G.field_scale,mul_pow,pow_add,pow_mul,smul_smul,smul_smul]
    congr 1
    ring
  have h₂ : Homogeneous (3+2*j) (Poly.field m (i e)) := by
    intro c y
    obtain ⟨x,rfl⟩ := (layout a).surjective y
    rw [← map_smul,← he,← he,h₁,map_smul]
  have hu (y) : Poly.field m (i e) y = 0 ↔ y = 0 := by
    obtain ⟨x,rfl⟩ := (layout a).surjective y
    rw [← he,EmbeddingLike.map_eq_zero_iff,EmbeddingLike.map_eq_zero_iff,hgz]
  have hne : ∃ y, Poly.field m (i e) y ≠ 0 := by
    obtain ⟨x,hx⟩ := H.nonzero (by omega)
    refine ⟨layout a x,fun h => hx ((hz x).mpr ?_)⟩
    exact EmbeddingLike.map_eq_zero_iff.mp ((hu _).mp h)
  have hL := lip (F := f) hf e
  have hs' := ls_speed_iff hL (lip (F := g) hg e) ((hz 0).mpr rfl)
    (fun x => sq x ^ j) (sq_pow_pos j) (sq_cont.continuous.pow j) (fun _ => rfl)
  refine ⟨Poly.homogeneous_domain (by omega) h₂ hne,h₂,hu,?_⟩
  rw [← (Moments.coordinates (layout a).toContinuousLinearEquiv he).1,hs']
  exact ⟨Dynamics.Damped.necessary hL,fun h => (H.controlled h hL).ls hL⟩

end Stability.Uniform.Tensor
