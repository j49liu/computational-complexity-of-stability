import Stability.AppendixC.SlitShift

/-! # A monotone finite-time approximation to the shifted set

Only rows `2*(h+1+i)` need a machine trace. All other rows are
available at every stage. The approximation is uniform in the shift,
program, time bound and row index. -/

namespace Stability.Slit.Interpolation
open Scalar.Machine Encodable Rates.Universal

private def index (h j : ℕ) := j/2 - (h+1)

private def instanceCode (e i : ℕ) := encodeInstance (program e) (encode (data e,i))

def plan (h e n : ℕ) : Set ℕ :=
  {j | j ≠ 2*(h+1+index h j) ∨ BoundedTrace (instanceCode e (index h j)) n}

theorem plan_mono (h e : ℕ) : Monotone (plan h e) := by
  intro m n hmn j hj
  exact Or.imp_right (boundedTrace_mono hmn) hj

theorem plan_large (h e n N : ℕ) : ∃ j ≥ N, j ∈ plan h e n :=
  ⟨2*N+1,by omega,Or.inl (by omega)⟩

theorem plan_iff (h e j : ℕ) : (∃ n, j ∈ plan h e n) ↔
    ¬ ∃ m : ℕ, 0 < m ∧ j = 2*m ∧ ¬Shift h e m := by
  rw [missing_double_iff]
  constructor
  · rintro ⟨n,hn⟩ ⟨i,hi,hmiss⟩
    have hx : index h j = i := by unfold index; omega
    rcases hn with hn|hn
    · exact hn (by rw [hx,hi])
    rw [hx] at hn
    exact hmiss (boundedTrace_sound hn)
  intro hh
  by_cases he : j = 2*(h+1+index h j)
  · have hu : U e (index h j) := by
      by_contra h'
      exact hh ⟨_,he,h'⟩
    obtain ⟨n,hn⟩ := (predicate_iff_exists_bound (instanceCode e (index h j))).mp hu
    exact ⟨n,Or.inr hn⟩
  exact ⟨0,Or.inl he⟩

theorem plan_pr : PrimrecPred (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2 ∈ plan z.1 z.2.1 z.2.2.1) := by
  have hj : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have he : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) := Primrec.fst.comp .snd
  have hi : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => index z.1 z.2.2.2) :=
    Primrec.nat_sub.comp (Primrec.nat_div.comp hj (.const 2)) (Primrec.succ.comp .fst)
  have hc := encodeInstance_primrec₂.comp (program_primrec.comp he)
    (Primrec.encode.comp ((data_primrec.comp he).pair hi))
  exact (Primrec.eq.comp hj (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_add.comp (Primrec.succ.comp .fst) hi))).not.or
    (boundedTrace_primrecRel.comp hc (Primrec.fst.comp (Primrec.snd.comp .snd)))

theorem plan_comp : ComputablePred (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2 ∈ plan z.1 z.2.1 z.2.2.1) := by
  obtain ⟨d,hd⟩ := plan_pr
  exact ⟨d,hd.to_comp⟩

end Stability.Slit.Interpolation

