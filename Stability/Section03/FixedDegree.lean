import Stability.Section03.LSCoding
import Stability.Section03.DegreeBoost

/-!
# The exact-degree choice for the cleared four-coordinate pulse law

Both pieces of the cleared formula have a fixed list bound. The actual
degree of the part multiplied by the boost can depend on the input.
Its clock component is nonzero at the fixed pair of unit vectors.
-/

noncomputable section
namespace Stability.Pulses.Word.Common
open Plane Pad Power Coordinate Coding

variable {U V W : Chart → ℝ} (g : Common U V W)

def primary : Four :=
  let z := g.Q * MvPolynomial.C (1/2 : ℚ)
  ⟨mask * (-z * .X z₂),mask * (z * .X z₁),
    mask * (g.A * .X w₁ - g.B * .X w₂),mask * (g.A * .X w₂ + g.B * .X w₁)⟩

def correction : Four :=
  ⟨0,0,mask * (-g.C * .X w₁),mask * (-g.C * .X w₂)⟩

theorem separate (ℓ : ℕ) (p : Point) :
    (g.cleared ℓ).read p = chi ℓ p • g.primary.read p + g.correction.read p := by
  ext <;> simp [cleared,Four.read,primary,correction] <;> ring

def sample : Space 2 := (![1,0],![1,0])

def unitChart (e : ℕ) : Chart where
  e := e
  t := ⟨1,one_pos⟩
  x := (1,0)
  θ := 0
  pt := atPoint e sample
  parameter := rfl
  time := by simp [atPoint,sample,zSq]
  radius := by simp [atPoint,sample,wSq]
  pos := one_pos
  clock_cos := by simp [atPoint,sample,zSq]
  clock_sin := by simp [atPoint,sample,zSq]
  phase_cos := by simp [atPoint,sample,wSq]
  phase_sin := by simp [atPoint,sample,wSq]

theorem primary_ne (e : ℕ) : g.primary.read (atPoint e sample) ≠ 0 := by
  have h : 0 < value (atPoint e sample) g.Q := g.pos (unitChart e)
  intro he
  have hh : (g.primary.read (atPoint e sample)).1.2 = 0 := congrArg (fun x => x.1.2) he
  simp [primary,Four.read,zSq,wSq,atPoint,sample] at hh
  simp [sample] at h
  exact h.ne' hh

/-- A single threshold covers all inputs. The chosen exponent never
exceeds the target degree, even if cancellation changes the leading term. -/
theorem exact_lists :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ f ℓ : ℕ → ℕ, Primrec f ∧ Primrec ℓ ∧ ∀ e,
      ℓ e ≤ d ∧ Poly.Domain 2 d (f e) ∧
      ∀ x, coords (Poly.field 2 (f e) x) = (g.cleared (ℓ e)).read (atPoint e x) := by
  obtain ⟨u,hu,h₁⟩ := Coding.encode g.primary
  obtain ⟨v,hv,h₂⟩ := Coding.encode g.correction
  let A := Poly.decode 2 ∘ u
  let B := Poly.decode 2 ∘ v
  have ha := (Poly.decode_pr 2).comp hu
  have hb := (Poly.decode_pr 2).comp hv
  refine ⟨max (Poly.bound (A 0)) (Poly.bound (B 0)),fun d hd => ?_⟩
  let ℓ := fun e => d - Degree.top (A e)
  let f := fun e => Poly.encode (Degree.adjust d (A e) (B e))
  have he (e : ℕ) (x : Space 2) :
      coords (Poly.field 2 (f e) x) = (g.cleared (ℓ e)).read (atPoint e x) := by
    unfold f
    rw [Poly.field,Poly.decode_encode,Degree.adjust_eval,g.separate,
      ← (h₁ e).2,← (h₂ e).2]
    rfl
  refine ⟨f,ℓ,(Poly.encode_pr 2).comp ((Degree.adjust_pr d).comp ha hb),
    Primrec.nat_sub.comp (.const d) (Degree.top_pr.comp ha),fun e =>
      ⟨Nat.sub_le _ _,⟨?_,?_⟩,he e⟩⟩
  · apply coords_injective
    rw [he,g.on_planes]
    · rfl
    · exact Or.inl (by simp [zSq,atPoint])
  · unfold f
    rw [Poly.decode_encode]
    apply Degree.adjust_degree
    · intro hz
      have xx := (h₁ e).2 sample
      change coords (Poly.eval (A e) sample) = _ at xx
      rw [hz] at xx
      exact g.primary_ne e xx.symm
    · exact (h₁ e).1.trans_le (max_le_iff.mp hd).1
    · exact (h₂ e).1.trans_le (max_le_iff.mp hd).2

end Stability.Pulses.Word.Common
