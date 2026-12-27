import Stability.Section07.ChartInfinite
import Stability.Section06.PeriodSegmentDuration
import Stability.Section06.PeriodSegmentLift

/-! # A lift of every two-sided execution

Choose the duration bounds once for the whole network. On an execution
the exact terminal place of each passage is the initial place of the
next one. The resulting trajectory stays in a single compact set and
recovers the prescribed word pair up to both ends of each passage. -/
namespace Stability.Period.Routing.Chart.Segment.Network
open Set Stack Routing.Cross
open Stability.Period.Section (code)
open Stability.Radial.Lift.Chart (infinite_glue)

variable {V J : Type} {b : ℕ} {R η : ℝ} {N : Set U} {G : U → U}
  {g : Graph V J b} (p : Network N G R η g) (h : Width b R η)

def Infinite : Prop :=
  ∃ δ > (0:ℝ), ∃ B > (0:ℝ), IsCompact p.interior ∧ p.interior ⊆ N ∧
    ∀ (j : ℤ → J) (u : ℤ → Bool → Word b),
      (∀ i, g.dst (j i) = g.src (j (i+1))) →
      (∀ i, Matches (g.action (j i)) (u i) (u (i+1))) →
      ∃ (t : ℤ → ℝ) (v : ℝ → U), t 0 = 0 ∧ StrictMono t ∧
        (∀ s, ∃ i, s ∈ Ico (t i) (t (i+1))) ∧
        (∀ i, δ ≤ t (i+1) - t i ∧ t (i+1) - t i ≤ B) ∧
        (∀ i, v (t i) = (p.site (g.src (j i))).place h (u i)) ∧
        (∀ i, v (t (i+1)) = (p.site (g.dst (j i))).place h (u (i+1))) ∧
        (∀ i, ∀ s ∈ Icc (t i) (t (i+1)), v s ∈ (p.tube (j i)).interior ∧
          ∃ z ∈ Icc (0:ℝ) 1 ×ˢ core R η (g.action (j i)),
            v s = (p.tube (j i)).embed z ∧
              code (p.tube (j i)).err z.1 z.2 = encode R (u i)) ∧
        ∀ s, HasDerivAt v (G (v s)) s ∧ v s ∈ p.interior

variable [Finite V] [Finite J]

theorem infinite (p : Network N G R η g) (h : Width b R η) : p.Infinite h := by
  choose d hd lift using fun k => (p.tube k).timed h
  obtain ⟨δ,hδ,hmin⟩ := ((finite_range d).insert 1).isCompact.exists_isLeast
    (insert_nonempty _ _)
  have hp : 0 < δ := by
    rcases mem_insert_iff.mp hδ with rfl | ⟨k,rfl⟩
    · exact zero_lt_one
    · exact hd k
  have hlo (k : J) : δ ≤ d k := hmin (mem_insert_of_mem _ (mem_range_self k))
  obtain ⟨M,hM⟩ := (finite_range fun k => 1/(p.tube k).speed).bddAbove
  have hup (k : J) : 1/(p.tube k).speed ≤ max 1 M :=
    (hM (mem_range_self k)).trans (le_max_right _ _)
  refine ⟨δ,hp,max 1 M,zero_lt_one.trans_le (le_max_left _ _),
    (p.compact h).1,(p.compact h).2,?_⟩
  intro j u next hm
  choose D γ low high start finish arc using
    fun i => lift (j i) (u i) (u (i+1)) (hm i)
  have bound (i : ℤ) : δ ≤ D i := (hlo _).trans (low i)
  have glue (i : ℤ) : γ i (D i) = γ (i+1) 0 := by
    rw [finish,start,next]
  have move (i : ℤ) (s : ℝ) (hs : s ∈ Icc 0 (D i)) :
      HasDerivAt (γ i) (G (γ i s)) s ∧ γ i s ∈ p.interior :=
    ⟨(arc i s hs).1,Or.inr (mem_iUnion.mpr ⟨j i,(arc i s hs).2.1⟩)⟩
  obtain ⟨t,v,h₀,step,mono,cover,piece,orbit⟩ := infinite_glue D γ hp bound glue move
  have length (i : ℤ) : t (i+1) - t i = D i := by rw [step,add_sub_cancel_left]
  have before (i : ℤ) : t i ≤ t (i+1) := (mono (show i < i+1 by omega)).le
  refine ⟨t,v,h₀,mono,cover,?_,?_,?_,?_,orbit⟩
  · intro i
    rw [length]
    exact ⟨bound i,(high i).trans (hup _)⟩
  · intro i
    rw [piece i _ (left_mem_Icc.mpr (before i)),sub_self,start]
  · intro i
    rw [piece i _ (right_mem_Icc.mpr (before i)),length,finish]
  intro i s hs
  rw [piece i _ hs]
  exact (arc i _ ⟨sub_nonneg.mpr hs.1,sub_le_iff_le_add'.mpr ((step i) ▸ hs.2)⟩).2

end Stability.Period.Routing.Chart.Segment.Network
