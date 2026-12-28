import Stability.AppendixD.Clock.Harmonics

/-! Alternating arcs in cyclic order. A pole starts a negative arc
and a zero starts the next positive arc. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real Clock Set
variable {m : ℕ} [NeZero m]

abbrev Endpoint (m : ℕ) := Fin m × Bool

def jump (A D : Fin m → ℝ) (j : Endpoint m) :=
  if j.2 then A j.1 - D j.1 else D j.1 - A (j.1-1)

@[simp] theorem jump_pole (A D : Fin m → ℝ) (i : Fin m) :
    jump A D (i,false) = D i - A (i-1) := rfl

@[simp] theorem jump_zero (A D : Fin m → ℝ) (i : Fin m) :
    jump A D (i,true) = A i - D i := rfl

theorem balanced (A D : Fin m → ℝ) : ∑ j, jump A D j = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,jump_zero,jump_pole,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h := (Equiv.subRight (1 : Fin m)).sum_comp A
  change ∑ i, A (i-1) = ∑ i, A i at h
  rw [h]
  ring

def schedule (A D : Fin m → ℝ) (t b : Endpoint m → ℝ) (g : ℝ)
    (ht : ∀ j, t j ∈ Ioo 0 (2*π)) (hop : ∀ j, b j * jump A D j < 0) :
    Schedule (Endpoint m) where
  endpoint := t
  interior := ht
  residue := b
  jump := jump A D
  opposite := hop
  balanced := balanced A D
  start := A (0-1)
  constant := g

end Stability.Isolation.Offsets
