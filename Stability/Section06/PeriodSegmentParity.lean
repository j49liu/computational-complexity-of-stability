import Stability.Section06.PeriodSegmentWordLevels
import Stability.Section06.PeriodRationalPaths

/-! # Parity of the marked crossings in a wire chart

At a zero of a word the clock of the active letter has positive
derivative. All marked levels lie strictly between the two pauses, so
the sign prescribed by a tube agrees with the vertex sign on overlaps. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Filter Topology Routing.Cross Tube.Motion

variable {x y : ℝ}

theorem word_deriv (s : Pull.System x y) (F : Z → ℝ) (h0 : F (basepoint x y) ≠ 0)
    (hd : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, F (loop s i t) = 0 →
      ∃ d, d ≠ 0 ∧ HasDerivAt (fun u => F (loop s i u)) d t)
    (w : List Loop) (t : ℝ) (ht : F (word s w t).1 = 0) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (fun u => F (word s w u).1) d t := by
  have hn : (word s w t).1 ≠ basepoint x y := fun h => h0 (by rwa [h] at ht)
  obtain ⟨l,i,_,_,hu,hp,he⟩ := word_running s w hn
  rw [he.self_of_nhds] at ht
  obtain ⟨d,hd₀,hd'⟩ := hd i _ hu ht
  have hc := ((clock_smooth w l).differentiable (by simp) t).hasDerivAt
  refine ⟨_,mul_ne_zero hd₀ hp.ne',(hd'.comp t hc).congr_of_eventuallyEq ?_⟩
  exact he.mono fun _ h => congrArg F (congrArg Prod.fst h)

theorem wire_parity {J : Type} (s : Pull.System x y) (F B : Z → ℝ)
    (h0 : F (basepoint x y) ≠ 0)
    (lev : ∀ i, ∃ L : Finset ℝ, Even L.card ∧ ∀ t, t ∈ L ↔
      t ∈ Icc (0:ℝ) 1 ∧ F (loop s i t) = 0 ∧ 0 < B (loop s i t))
    (hd : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, F (loop s i t) = 0 →
      ∃ d, d ≠ 0 ∧ HasDerivAt (fun u => F (loop s i u)) d t)
    (r : U → Z) (τ : U → ℝ) (hc : Continuous τ) (w : J → List Loop)
    (V : Set U) (A : J → Set U) (hv : IsOpen V) (ha : ∀ j, IsOpen (A j))
    (hb : ∀ q ∈ V, r q = basepoint x y)
    (he : ∀ j, ∀ q ∈ A j, r q = (word s (w j) (τ q)).1)
    (hdis : Pairwise fun j k => Disjoint (A j) (A k))
    (hend : ∀ j, ∀ q ∈ A j, q ∈ V → τ q ∉ Icc (1/4:ℝ) (3/4)) :
    Parity (V ∪ ⋃ j, A j) (fun q => F (r q)) (fun q => B (r q)) := by
  choose L hp hL using fun j => word_levels s F B h0 lev (w j)
  let D : J → Routing.Tube (Fin 3) := fun j => ⟨A j,τ,L j⟩
  refine Parity.of_tubes V D hv ?_ ?_ ?_ ?_ ?_
  · intro q hq h
    exact h0 ((congrArg F (hb q hq)).symm.trans h.1)
  · intro q hq
    exact hq.imp_right mem_iUnion.mp
  · intro j
    refine Routing.Tube.valid_of_deriv (D j) (ha j)
      (fun _ _ => hc.continuousAt) (hp j) ?_ ?_
    · intro q hq
      rw [he j q hq]
      exact hL j (τ q)
    intro q hq hq'
    obtain ⟨d,hd₀,hg⟩ := word_deriv s F h0 hd (w j) (τ q) ((hL j _).mp hq').1
    exact ⟨_,d,hg,hd₀,((ha j).eventually_mem hq).mono fun u hu => congrArg F (he j u hu)⟩
  · intro j q hq hv'
    have hm (t) (ht : t ∈ L j) : t ∈ Ioo (1/4:ℝ) (3/4) := by
      have hz := ((hL j t).mp ht).1
      constructor
      · by_contra! ht'
        rw [word_start s _ ht'] at hz
        exact h0 hz
      by_contra! ht'
      rw [word_finish s _ ht'] at hz
      exact h0 hz
    rcases lt_or_ge (τ q) (1/4) with ht|ht
    · exact .inl fun t h => ht.trans (hm t h).1
    have ht' : 3/4 < τ q := lt_of_not_ge fun hu => hend j q hq hv' ⟨ht,hu⟩
    exact .inr fun t h => (hm t h).2.trans ht'
  intro j k hjk q hj hk
  exact (disjoint_left.mp (hdis hjk) hj hk).elim

end Stability.Period.Routing.Chart.Segment
