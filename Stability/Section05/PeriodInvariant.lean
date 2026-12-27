import Stability.Section05.PeriodGluing

/-! # Affine transport is invariant under fixed-endpoint deformations -/
noncomputable section
namespace Stability.Period.Pull
open Set

theorem congr_carries {T S : ℝ → Law} (h : EqOn T S Picard.I) (u v : ℝ × ℝ) :
    Law.Carries T u v ↔ Law.Carries S u v := by
  have he (x y) : Law.Solves T x y ↔ Law.Solves S x y := by
    unfold Law.Solves
    exact forall_congr' fun t => forall_congr' fun ht => by rw [h ht]
  simp only [Law.Carries,he]

namespace Param

def travel (L : List (Param ℝ)) := Law.Piecewise (L.map (fun p => p.law 1))

theorem travel_cons (p : Param ℝ) (L : List (Param ℝ)) (u v : ℝ × ℝ) :
    travel (p :: L) u v ↔ ∃ w, Law.Carries (p.law 1) u w ∧ travel L w v := Iff.rfl

theorem travel_slice {L : List (Param Sq)} (h : ∀ F ∈ L, F.strip) {s : ℝ}
    (hs : s ∈ Picard.I) (u v : ℝ × ℝ) :
    travel (L.map (fun F => F.slice s)) u v ↔ Law.Piecewise (laws L s) u v := by
  induction L generalizing u with
  | nil => rfl
  | cons F L ih =>
    rw [List.map_cons,travel_cons]
    change _ ↔ ∃ w, Law.Carries (F.along s) u w ∧ Law.Piecewise (laws L s) w v
    exact exists_congr fun w => and_congr
      (congr_carries ((h _ (List.mem_cons_self ..)).along hs) u w)
      (ih (fun G hg => h _ (List.mem_cons_of_mem _ hg)) w)

/-- A grid of C² strips, with vertical seams specified by equality on
the path intervals. The strips need not have matching velocities
across a corner. -/
inductive Deform : List (Param ℝ) → List (Param ℝ) → Prop where
  | refl (L : List (Param ℝ)) : Deform L L
  | film {L : List (Param Sq)} {p q : Param ℝ} :
      Chain L p q → Still p → Still q →
      Deform (L.map (fun F => F.slice 0)) (L.map (fun F => F.slice 1))
  | equal {p q : Param ℝ} : p.path → q.path → Same p q → Deform [p] [q]
  | symm {L K : List (Param ℝ)} : Deform L K → Deform K L
  | trans {L K M : List (Param ℝ)} : Deform L K → Deform K M → Deform L M
  | append {L K M N : List (Param ℝ)} : Deform L K → Deform M N → Deform (L ++ M) (K ++ N)

theorem travel_append (L K : List (Param ℝ)) (u v : ℝ × ℝ) :
    travel (L ++ K) u v ↔ ∃ w, travel L u w ∧ travel K w v := by
  induction L generalizing u with
  | nil => simp [travel,Law.Piecewise]
  | cons F L ih =>
    rw [List.cons_append,travel_cons]
    simp only [ih,travel_cons]
    exact ⟨fun ⟨w,hw,x,hx,hv⟩ => ⟨x,⟨w,hw,hx⟩,hv⟩,
      fun ⟨x,⟨w,hw,hx⟩,hv⟩ => ⟨w,hw,x,hx,hv⟩⟩

variable {L K : List (Param ℝ)}

theorem Deform.invariant (h : Deform L K) (u v : ℝ × ℝ) : travel L u v ↔ travel K u v := by
  induction h generalizing u v with
  | refl => rfl
  | film hc hp hq =>
    rw [travel_slice hc.strips (left_mem_Icc.mpr zero_le_one),
      travel_slice hc.strips (right_mem_Icc.mpr zero_le_one)]
    exact hc.homotopy hp hq u v
  | equal hp hq he =>
    simp only [travel_cons,congr_carries (he.law hp hq)]
  | symm _ ih => exact (ih u v).symm
  | trans _ _ ih ik => exact (ih u v).trans (ik u v)
  | append _ _ ih ik =>
    rw [travel_append,travel_append]
    exact exists_congr fun w => and_congr (ih u w) (ik w v)

/-- The affine bijection (with determinant one by construction of
`Arrow`) works for the original path and every such deformation. -/
theorem period_flat (h : ∀ p ∈ L, p.path) :
    ∃ U : Arrow, Function.Bijective U.act ∧
      ∀ K, Deform L K → ∀ u v, travel K u v ↔ v = U.act u := by
  obtain ⟨U,hU,hf⟩ := piecewise_affine L h
  exact ⟨U,hU,fun _ hK u v => (hK.invariant u v).symm.trans (hf u v)⟩

end Param
end Stability.Period.Pull
