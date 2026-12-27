import Stability.Section09.Diagonal

/-! # Polarization of integer polynomial evaluation -/
noncomputable section
namespace Stability.Reward.Arithmetic
open MvPolynomial
variable {ι J K : Type}

def Graph (p : MvPolynomial ι ℤ) : Prop :=
  ∀ (J : Type) (u : ι → J) (j : J),
    System (fun x => x j = eval (x ∘ u) p)

namespace Graph
variable {p q : MvPolynomial ι ℤ}

theorem add (hp : Graph p) (hq : Graph q) : Graph (p+q) := by
  intro J u j
  let v : ι → J ⊕ Bool := Sum.inl ∘ u
  have h := (hp _ v (.inr false)).both ((hq _ v (.inr true)).both (System.equation
    (.input (Sum.inl j)) ((Diagonal.input (Sum.inr false)).add (.input (Sum.inr true)))))
  apply h.eliminate.congr
  intro x
  simp only [Sum.elim_inr,Sum.elim_inl,map_add]
  change (∃ w : Assignment Bool, w false = eval (x ∘ u) p ∧
    w true = eval (x ∘ u) q ∧ x j = w false + w true) ↔ _
  constructor
  · rintro ⟨w,hw,hv,he⟩
    rw [he,hw,hv]
  · exact fun he => ⟨fun b => cond b (eval (x ∘ u) q) (eval (x ∘ u) p),rfl,rfl,he⟩

theorem mul_X (hp : Graph p) (i : ι) : Graph (p * X i) := by
  intro J u j
  let v : ι → J ⊕ Bool := Sum.inl ∘ u
  let a : J ⊕ Bool := .inr false
  let b : J ⊕ Bool := .inr true
  let l : J ⊕ Bool := .inl (u i)
  let r : J ⊕ Bool := .inl j
  have h₁ := System.equation (Diagonal.input b) ((Diagonal.input a).add (.input l))
  have h₂ := System.equation ((Diagonal.input r).add (.input r))
    (((Diagonal.square b).sub (.square a)).sub (.square l))
  apply ((hp _ v a).both (h₁.both h₂)).eliminate.congr
  intro x
  rw [map_mul,eval_X]
  change (∃ w : Assignment Bool, w false = eval (x ∘ u) p ∧
    w true = w false + x (u i) ∧ x j + x j = w true ^ 2 - w false ^ 2 - x (u i)^2) ↔
    x j = eval (x ∘ u) p * x (u i)
  constructor
  · rintro ⟨w,hw,hv,he⟩
    rw [hv,hw] at he
    linarith
  · intro he
    let y := eval (x ∘ u) p
    refine ⟨fun t => cond t (y + x (u i)) y,rfl,rfl,?_⟩
    change x j + x j = (y + x (u i))^2 - y^2 - x (u i)^2
    rw [he]
    dsimp [y]
    ring

theorem all (p : MvPolynomial ι ℤ) : Graph p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro J u j
    simp only [eval_C]
    exact System.equation (.input j) (.constant a)
  | add _ _ h g => exact h.add g
  | mul_X _ i h => exact h.mul_X i

end Graph

end Stability.Reward.Arithmetic

