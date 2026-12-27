import Stability.AppendixC.SlitBinomial
import Stability.AppendixC.SlitFieldName
import Stability.AppendixC.SlitPromise

/-! One family for all three tests. The rational parameter and
the initial shift are chosen before the input program is read. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar Rates
variable {K : ℝ} {n k : ℕ}

structure Instance (K : ℝ) (k : ℕ) (G : Power.Space n → Power.Space n)
    (e : ℕ) (F : Power.Space n → Power.Space n) : Prop where
  common : Common K k G F
  las : ODE.LAS F ↔ Index.Cofinite e
  gas : ODE.GAS F ↔ Index.Total e
  free : Period.Free F ↔ Index.Cofinite e

theorem Instance.cycles {e : ℕ} {G F : Power.Space n → Power.Space n}
    (h : Instance K k G e F) (hn : ¬ ODE.LAS F) (r : ℝ) (hr : 0 < r) :
    ∃ (γ : ℝ → Power.Space n) (d : ℝ), ODE.Solves F (γ 0) γ ∧ 0 < d ∧
    (∃ u ∈ Set.Ioo 0 d, γ u ≠ γ 0) ∧
    ∀ t, 0 ≤ t → γ (t+d) = γ t ∧ ‖γ t‖ < r := by
  by_contra he
  exact hn (h.las.mpr (h.free.mp ⟨r,hr,he⟩))

/-- Retain the formula for the unpadded fields for the restriction
to nonpolynomial Taylor inputs in Theorem 1.1. -/
theorem realization_data (hk : 1 < K) (k m : ℕ) :
    ∃ (G : Power.Space (3+m) → Power.Space (3+m)) (F : ℕ → Power.Space 3 → Power.Space 3),
      (∀ e, F e 0 = 0) ∧ (∀ i, Named (fun e x => (F e x).1 i)) ∧
      (∀ i, Named (fun e x => (F e x).2 i)) ∧
      (∀ e, Instance K k G e (extend (F e) m)) ∧
      ∀ e, ∃ (C : ℚ) (H : ℂ → ℂ), Differentiable ℂ H ∧ F e = Space.realField C H := by
  obtain ⟨C,hc,h₁,hu⟩ := parameter hk
  have hc₀ : 0 < (C:ℝ) := by linarith
  let b := ⌈5/((C:ℝ)-2)⌉₊
  obtain ⟨c,hc',ha⟩ := Interpolation.effective
  choose a H h using fun e => ha (b,e,k)
  have hname := binomial (c := fun e => c (b,e,k)) (a := a) (F := H)
    (hc'.comp ((Computable.const b).pair (Computable.fst.pair (.const k))) .snd).to₂
    (fun e => (h e).coeff) (fun e => (h e).cap_bound) (fun e => (h e).series)
  obtain ⟨hz,hy⟩ := Space.realField_named C hname
  let G := Space.realField C (fun _ => 0)
  refine ⟨extend G m,fun e => Space.realField C (H e),fun _ => Space.real_zero _ _,hz,hy,?_,?_⟩
  case refine_2 =>
    exact fun e => ⟨C,H e,fun z => ((h e).entire z (Set.mem_univ _)).differentiableAt,rfl⟩
  intro e
  have hf : Differentiable ℂ (H e) :=
    fun z => ((h e).entire z (Set.mem_univ _)).differentiableAt
  have hp := Space.real_promised hk hc₀ hu hf
  have hdet := (h e).pattern.detection hc h₁.le (Nat.le_ceil _) hf (h e).unit (h e).reflection
  have hb : EuclideanBound K (Space.realField C (H e)) :=
    fun _ _ hγ _ ht => Space.real_growth hk hc₀ hu hf hγ ht
  have he := extend_jet (Space.real_smooth C hf)
    (Space.real_smooth C (F := fun _ => 0) (differentiable_const _))
    (Space.real_jet C (h e).series (h e).jet) m
  have hp' := extend_promised hp m
  refine ⟨⟨⟨fun x => ⟨hp'.2.2 x,?_⟩,hp'.2.1,extend_growth hk.le hb m⟩,he⟩,?_,?_,?_⟩
  · rintro rfl
    exact extend_zero (Space.real_zero _ _) m
  · exact (extend_las _ m).trans ((Space.real_las_iff hk hc₀ hu hf).trans
      (hdet.1.trans (eventually_iff_cofinite e)))
  · exact (extend_gas _ m).trans ((Space.real_gas_iff hk hc₀ hu hf).trans
      (hdet.2.2.trans (forall_iff_total e)))
  exact (extend_free _ m).trans ((Space.real_free_iff hk hc₀ hu hf).trans
    (hdet.2.1.trans (eventually_iff_cofinite e)))

theorem realization (hk : 1 < K) (k m : ℕ) :
    ∃ (G : Power.Space (3+m) → Power.Space (3+m)) (F : ℕ → Power.Space 3 → Power.Space 3),
      (∀ e, F e 0 = 0) ∧ (∀ i, Named (fun e x => (F e x).1 i)) ∧
      (∀ i, Named (fun e x => (F e x).2 i)) ∧
      ∀ e, Instance K k G e (extend (F e) m) := by
  obtain ⟨G,F,hz,h₁,h₂,hi,_⟩ := realization_data hk k m
  exact ⟨G,F,hz,h₁,h₂,hi⟩

end Stability.Slit
