import Stability.AppendixD.SmallParameter
import Stability.AppendixD.Offsets.Grid

/-! # A computable clock interval for every input index

The integer bounding the weight is fixed by the grid. Its choice is
independent of the index, so the program needs only integer arithmetic
on the coefficients of the two prescribed harmonic sums.
-/
noncomputable section
namespace Stability.Isolation.Offsets.Plan
open Plane Scalar Numeric Real Clock Grid ClockTime Set

variable {f g : Test} (p : Plan f g)

structure Choice where
  A : ℕ
  pos : 1 ≤ (A:ℝ)
  bound : ∀ t, |weight p.m (10^6) t| ≤ A
  code : ℕ → QCode
  primitive : Primrec code
  positive : ∀ e, 0 < val (code e)
  cutoff : ∀ e, val (code e) ≤ p.cutoff e
  small : ∀ e s, 0 < s → s ≤ val (code e) →
    Small (M p.L) s A (p.momentBound A e)

theorem choose_clock : Nonempty p.Choice := by
  obtain ⟨A,hA,hB⟩ := grid_weight_bound p.m
  obtain ⟨c,hc,h⟩ := ClockTime.cutoff (M p.L) A (Nat.cast_nonneg _)
    (p.momentBound_prim A) (Primrec.succ.comp p.total_prim)
  exact ⟨⟨A,by exact_mod_cast hA,hB,c,hc,fun e => (h e).1,
    fun e => (h e).2.1,fun e => (h e).2.2⟩⟩

namespace Choice
variable {p} (z : p.Choice) {e : ℕ} {s : ℝ}

def limit (z : p.Choice) (e : ℕ) := val (z.code e)

theorem lt_one (e : ℕ) : z.limit e < 1 := (z.cutoff e).trans_lt (p.cutoff_lt e)

def device (hs : 0 < s) (hu : s ≤ z.limit e) :=
  p.clock hs (hu.trans (z.cutoff e))

def base (hs : 0 < s) (hu : s ≤ z.limit e) : ClockTime.Signal z.A where
  W := weight p.m (10^6)
  P := (z.device hs hu).primitive
  weight := weight_continuous _ (by norm_num)
  angle := (z.device hs hu).continuous
  wper := weight_periodic _ _
  pper := (z.device hs hu).periodic
  bound := z.bound

def oscillation (hs : 0 < s) (hu : s ≤ z.limit e) :=
  (z.base hs hu).scale (M p.L) hs

end Choice
end Stability.Isolation.Offsets.Plan
