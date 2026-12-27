import Stability.Section03.LSPropagation
import Stability.Section03.LSTaylor

/-! The exact flow word has a uniform polynomial Taylor remainder.
Substituting a sufficiently large inverse power of the clock gives the
required order even in the angular variable. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology ContDiff Stability.Pulses.Lie Real Rows

def result (w : List Letter) := trace w unitCurve

def err (w : List Letter) (U : Family) (b : ℕ) (p : Input) (r : ℝ) :=
  result w p r - p.x - r^b • U p.e p.t p.x

variable {w : List Letter} {U : Family} {b : ℕ}

theorem error_order (h : ∀ e t, Lead (eval w e t) b (U e t)) :
    Vanishes (b+1) (fun p r => (err w U b p r).1) ∧
      Vanishes (b+1) (fun p r => (err w U b p r).2) := by
  have he (p : Input) :
      ∃ R : ℝ → State, ContDiffAt ℝ ∞ R 0 ∧ ∀ r, err w U b p r = r^(b+1) • R r := by
    obtain ⟨R,hR,he⟩ := (h p.e p.t).expansion
    refine ⟨fun r => R (r,p.x),?_,fun r => ?_⟩
    · exact (hR p.x).comp (f := fun r => (r,p.x)) 0 (contDiffAt_id.prodMk contDiffAt_const)
    change (eval w p.e p.t).run (r,p.x) - p.x - _ = _
    rw [he]
    abel
  constructor
  · refine Eventually.of_forall fun z => ?_
    obtain ⟨R,hR,hE⟩ := he z.1
    exact ⟨fun r => (R r).1,hR.fst,Eventually.of_forall fun r => by dsimp only; rw [hE]; rfl⟩
  · refine Eventually.of_forall fun z => ?_
    obtain ⟨R,hR,hE⟩ := he z.1
    exact ⟨fun r => (R r).2,hR.snd,Eventually.of_forall fun r => by dsimp only; rw [hE]; rfl⟩

theorem uniform_remainder (h : ∀ e t, Lead (eval w e t) b (U e t)) :
    ∃ K : ℕ, ∀ᶠ z in regime, 0 ≤ z.2 →
      Runs w z.1.e z.1.t z.2 z.1.x (result w z.1 z.2) ∧
        ‖err w U b z.1 z.2‖ ≤ z.1.T^K * z.2^(b+1) := by
  obtain ⟨hu,hr⟩ := propagation w unitCurve bounded_unit
  obtain ⟨hv₁,hv₂⟩ := error_order h
  have hx : Highest (b+1) (fun p r => (err w U b p r).1) :=
    (((hu.1.sub bounded_unit.1) (b+1)).highest).sub
      (monomial_highest b (fun p => (U p.e p.t p.x).1))
  have hy : Highest (b+1) (fun p r => (err w U b p r).2) :=
    ((hu.2 (b+1)).highest).sub (monomial_highest b (fun p => (U p.e p.t p.x).2))
  obtain ⟨K,hK⟩ := hx.estimate hv₁
  obtain ⟨L,hL⟩ := hy.estimate hv₂
  refine ⟨max K L,?_⟩
  filter_upwards [hr,hK,hL,large 1] with z hz hk hl ht
  intro hpos
  refine ⟨hz,?_⟩
  rw [Prod.norm_def,max_le_iff]
  have he := pow_nonneg hpos (b+1)
  exact ⟨(hk hpos).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ht (le_max_left _ _)) he),
    (hl hpos).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (le_max_right _ _)) he)⟩

def small (p : Input) (H : ℕ) := (p.T^H)⁻¹

theorem choose_parameter (h : ∀ e t, Lead (eval w e t) b (U e t)) (J : ℕ) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ p : Input, H₀+2 ≤ p.T →
      p.e ≤ p.T → |p.x.1| ≤ p.T →
      Runs w p.e p.t (small p H) p.x (result w p (small p H)) ∧
      ‖result w p (small p H) - p.x - (p.T^(H*b))⁻¹ • U p.e p.t p.x‖ ≤
        (p.T^(H*b+J))⁻¹ := by
  obtain ⟨K,N,hN⟩ := uniform_remainder h
  refine ⟨N+K+J+1,fun H hH p ht he hx => ?_⟩
  have hp := p.pos
  have h₁ : 1 < p.T := by push_cast at ht; linarith
  have hε : 0 < small p H := by unfold small; positivity
  have hz : Zone N (p,small p H) := by
    refine ⟨?_,he,hx,?_⟩
    · push_cast at ht; dsimp; linarith
    · dsimp only
      rw [abs_of_pos hε]
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_right₀ h₁ (by omega : N < H))
  obtain ⟨hr,hh⟩ := hN _ hz hε.le
  refine ⟨hr,?_⟩
  have hb : (p.T^(H*b))⁻¹ = (small p H)^b := by rw [pow_mul,← inv_pow]; rfl
  rw [hb]
  apply hh.trans
  change p.T^K * ((p.T^H)⁻¹)^(b+1) ≤ (p.T^(H*b+J))⁻¹
  rw [inv_pow,← pow_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ h₁.le
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Stability.Pulses.Word
