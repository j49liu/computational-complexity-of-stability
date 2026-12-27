import Stability.AppendixB.FiveProgram
import Stability.Section01.Growth
import Stability.AppendixB.FivePad

/-! # Adding a contracting coordinate to an entire Taylor family

The coefficient query and the truncation algorithm remain primitive
recursive. The additional monomial is independent of the input, so
equal coefficients through any specified order remain equal. -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Euler Scalar Numeric

structure Family (k n : ℕ) where
  F : ℕ → Space n → Space n
  c : ℕ → Multi n → VectorCode n
  N : ℕ → ℕ → ℕ
  cp : Primrec₂ c
  np : Primrec₂ N
  hz : ∀ e, F e 0 = 0
  hs : ∀ e x, HasSum (fun r => monomial x r • Power.read (c e r)) (F e x)
  ht : ∀ e R d, AbsoluteTail (fun r => Power.read (c e r)) R d (N R d)
  hc : ∀ e e' r, degree r ≤ k → Power.read (c e r) = Power.read (c e' r)

def five (k : ℕ) : Family k 3 where
  F := oscillator k
  c := coeff k
  N := cutoff
  cp := coeff_pr k
  np := cutoff_pr
  hz := zero k
  hs := represents k
  ht := tail k
  hc := by
    intro e e' r hr
    rw [coeff,coeff,Poly.read_plus,Poly.read_plus,low_forcing _ _ _ hr,low_forcing _ _ _ hr]

namespace Family
variable {k n : ℕ} (f : Family k n)

def pad : Family k (n+1) where
  F e := FivePad.field (f.F e)
  c e := FivePad.coeff (f.c e)
  N R d := max 2 (f.N R d)
  cp := FivePad.coeff_pr f.cp
  np := Primrec.nat_max.comp (.const 2) f.np
  hz e := FivePad.zero (f.hz e)
  hs e := FivePad.represents (f.hs e)
  ht e R d := FivePad.tail (f.ht e R d)
  hc e e' := FivePad.agree (f.hc e e')

end Family
end Stability.Five.Program
