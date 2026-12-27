import Stability.Section03.FixedDegree
import Stability.Section03.LSReturns

/-!
# The remaining passage and launch obligations

The polynomial indices below are outputs of the explicit exact-degree
compiler. The uniform estimates concern angular arcs. Reading the arcs
off maximal physical solutions and proving the two section conditions
of Returns are separate obligations.
-/

noncomputable section
namespace Stability.Pulses.Word
open Plane Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m : ℕ}

structure Coded (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D J d : ℕ) where
  Q : Formula
  F : ℕ → Four
  n : ℕ
  B : ℕ
  M : ℕ
  exponent : ℕ → ℕ
  code : ℕ → ℕ
  positive : 0 < B ∧ 0 < M
  time : ∀ y : Chart, 0 < value y.pt Q
  planes : ∀ ℓ p, zSq p = 0 ∨ wSq p = 0 → (F ℓ).read p = 0
  implements : ∃ w H N, ∀ ℓ, Implements Q (F ℓ) w ℓ H N
  degree : ∀ e, Poly.Domain 2 d (code e)
  effective : Primrec code
  power : Primrec exponent
  bounded : ∀ e, exponent e ≤ d
  field : ∀ e x, Coding.coords (Poly.field 2 (code e) x) =
    (F (exponent e)).read (Coding.atPoint e x)
  returns : ∀ᶠ T : ℝ in atTop, ∀ ht : 0 < T, ∀ e : ℕ, (e:ℝ) ≤ T →
    (∀ s u r, Arc Q (F (exponent e)) (exponent e) e ⟨T,ht⟩ r s u → s ≤ u → u ≤ s + c →
      |(r s).x.1| + 1 ≤ T → |(r u).x.1 - (r s).x.1| ≤ drift n T) ∧
    (∀ r, Arc Q (F (exponent e)) (exponent e) e ⟨T,ht⟩ r 0 c → |(r 0).x.1| + 2 ≤ T →
      ‖(r c).x - (r 0).x - (T^B)⁻¹ •
        ((c^M * test P a D e T (r 0).x.1 (r 0).x.2,0) : State)‖ ≤
          (T^(B+(J+3)))⁻¹)

theorem coded_arcs (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D J : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, Nonempty (Coded P a D J d) := by
  obtain ⟨Q,F,n,B,M,hB,hM,hQ,hz,⟨U,V,W,g,rfl⟩,hi,h⟩ := cleared_return P a D J
  obtain ⟨d₀,hg⟩ := g.exact_lists
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨f,ℓ,hf,hℓ,hc⟩ := hg d hd
  refine ⟨⟨Q,g.cleared,n,B,M,ℓ,f,⟨hB,hM⟩,hQ,hz,hi,fun e => (hc e).2.1,
    hf,hℓ,fun e => (hc e).1,fun e => (hc e).2.2,?_⟩⟩
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin (d+1) => h i.val)] with T hT
  intro ht e he
  exact hT ⟨ℓ e,Nat.lt_succ_of_le (hc e).1⟩ ht e he

def Sections {P : MvPolynomial (Vars m) ℤ} {a : Axis m → ℕ} {D J d : ℕ}
    (A : Coded P a D J d) : Prop :=
  ∀ e, ∃ f X, ODE.Realizes f (Poly.field 2 (A.code e)) ∧ Returns (test P a D e) J f X

/-- Fix the actual polynomial lists first. It is enough to prove the
physical section statements for these lists at all sufficiently high degrees. -/
theorem reduce_to_sections :
    ∃ (m : ℕ) (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D J d₀ : ℕ)
      (A : ∀ d ≥ d₀, Coded P a D J d), 0 < D ∧ 0 < J ∧
      ∀ d (hd : d₀ ≤ d), Sections (A d hd) → PulseConstruction 2 d := by
  obtain ⟨m,P,a,D,J,hD,hJ,h⟩ := reduce_to_returns
  obtain ⟨d₀,h₀⟩ := coded_arcs P a D J
  let A := fun d hd => Classical.choice (h₀ d hd)
  exact ⟨m,P,a,D,J,d₀,A,hD,hJ,fun d hd hs =>
    h 2 d (A d hd).code (A d hd).effective.to_comp (fun e =>
      ⟨(A d hd).degree e,hs e⟩)⟩

end Stability.Pulses.Word
