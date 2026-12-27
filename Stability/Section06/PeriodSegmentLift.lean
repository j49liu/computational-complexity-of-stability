import Stability.Section06.PeriodSegmentTube

/-! # Finite lifts with prescribed initial and terminal sections

The graph may contain two idle half edges meeting at a private
midsection. The proof uses neither backward nor forward extensions
of the given list of edges. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (code)

variable {V J : Type} {b : ℕ} {R η : ℝ} {N K : Set U} {G : U → U}

/-- Join two consecutive pieces of the same vector field, with a full
derivative at the joining time even when one piece has zero duration. -/
theorem join {f g : ℝ → U} {d D : ℝ}
    (hf : ∀ t ∈ Icc 0 d, HasDerivAt f (G (f t)) t ∧ f t ∈ K)
    (hg : ∀ t ∈ Icc 0 D, HasDerivAt g (G (g t)) t ∧ g t ∈ K)
    (h : f d = g 0) :
    ∃ γ : ℝ → U, (∀ t ≤ d, γ t = f t) ∧ (∀ t ≥ 0, γ (d+t) = g t) ∧
      ∀ t ∈ Icc 0 (d+D), HasDerivAt γ (G (γ t)) t ∧ γ t ∈ K := by
  let γ := fun t => if t ≤ d then f t else g (t-d)
  have left (t) (ht : t ≤ d) : γ t = f t := by simp [γ,ht]
  have right (t) (ht : d ≤ t) : γ t = g (t-d) := by
    rcases ht.eq_or_lt with rfl|h'
    · simp [γ,h]
    · simp [γ,not_le.mpr h']
  refine ⟨γ,left,fun t ht => ?_,?_⟩
  · simpa using right (d+t) (by linarith)
  intro t ht
  have a (ha : t ≤ d) : HasDerivWithinAt γ (G (γ t)) (Iic d) t ∧ γ t ∈ K := by
    obtain ⟨h₁,h₂⟩ := hf t ⟨ht.1,ha⟩
    rw [left t ha]
    exact ⟨h₁.hasDerivWithinAt.congr left (left t ha),h₂⟩
  have c (hc : d ≤ t) : HasDerivWithinAt γ (G (γ t)) (Ici d) t ∧ γ t ∈ K := by
    obtain ⟨h₁,h₂⟩ := hg (t-d) ⟨sub_nonneg.mpr hc,by linarith [ht.2]⟩
    have hs := h₁.scomp t ((hasDerivAt_id' t).sub_const d)
    rw [one_smul] at hs
    rw [right t hc]
    exact ⟨hs.hasDerivWithinAt.congr right (right t hc),h₂⟩
  rcases lt_trichotomy t d with ha | rfl | hc
  · exact ⟨(a ha.le).1.hasDerivAt (Iic_mem_nhds ha),(a ha.le).2⟩
  · have hu := (a le_rfl).1.union (c le_rfl).1
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hu
    exact ⟨hu,(a le_rfl).2⟩
  · exact ⟨(c hc.le).1.hasDerivAt (Ici_mem_nhds hc),(c hc.le).2⟩

structure Graph (V J : Type) (b : ℕ) where
  src : J → V
  dst : J → V
  action : J → Move b

inductive Run (g : Graph V J b) :
    V → (Bool → Word b) → List J → V → (Bool → Word b) → Prop where
  | nil {i u} : Run g i u [] i u
  | cons {j u v w l k} : Matches (g.action j) u v →
    Run g (g.dst j) v l k w → Run g (g.src j) u (j::l) k w

structure Network (N : Set U) (G : U → U) (R η : ℝ) (g : Graph V J b) where
  site : V → Site N R η
  tube : ∀ j, Passage G (g.action j) (site (g.src j)) (site (g.dst j))

namespace Network

variable {g : Graph V J b} (p : Network N G R η g) (h : Width b R η)

/-- Besides the duration bound, record the cuts of a single trajectory
at all vertices and the exact recovered pair throughout each tube. -/
inductive Trace (p : Network N G R η g) (h : Width b R η) (B : ℝ) :
    (ℝ → U) → ℝ → V → (Bool → Word b) → List J → V → (Bool → Word b) → Prop where
  | nil {γ i u} : γ 0 = (p.site i).place h u → Trace p h B γ 0 i u [] i u
  | cons {γ δ : ℝ → U} {d D : ℝ} {j u v w l k} :
    Matches (g.action j) u v → 0 < d → d ≤ B →
    γ 0 = (p.site (g.src j)).place h u → γ d = (p.site (g.dst j)).place h v →
    (∀ t ∈ Icc 0 d, ∃ z ∈ Icc (0:ℝ) 1 ×ˢ core R η (g.action j),
      γ t = (p.tube j).embed z ∧ code (p.tube j).err z.1 z.2 = encode R u) →
    (∀ t ≥ 0, γ (d+t) = δ t) →
    Trace p h B δ D (g.dst j) v l k w →
    Trace p h B γ (d+D) (g.src j) u (j::l) k w

def interior := (⋃ i, (p.site i).interior) ∪ (⋃ j, (p.tube j).interior)

variable [Finite V] [Finite J]

theorem compact (h : Width b R η) : IsCompact p.interior ∧ p.interior ⊆ N := by
  have hs (i : V) := (p.site i).compact h.positive
  have ht (j : J) := (p.tube j).compact h
  exact ⟨(isCompact_iUnion (fun i => (hs i).1)).union (isCompact_iUnion (fun j => (ht j).1)),
    union_subset (iUnion_subset (fun i => (hs i).2)) (iUnion_subset (fun j => (ht j).2))⟩

/-- One compact subset and one upper bound work for all finite runs.
A prescribed pair at the initial section determines the point there. -/
theorem lift (p : Network N G R η g) (h : Width b R η) :
    ∃ (B : ℝ) (K : Set U), 0 < B ∧ IsCompact K ∧ K ⊆ N ∧
      ∀ {i u l k w}, Run g i u l k w →
        ∃ (D : ℝ) (γ : ℝ → U), 0 ≤ D ∧ D ≤ l.length * B ∧
          γ 0 = (p.site i).place h u ∧ γ D = (p.site k).place h w ∧
          (∀ t ∈ Icc 0 D, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ K) ∧
          p.Trace h B γ D i u l k w := by
  obtain ⟨M,hM⟩ := (finite_range (fun j => 1/(p.tube j).speed)).bddAbove
  let B := max 1 M
  have hb (j : J) : 1/(p.tube j).speed ≤ B := (hM (mem_range_self j)).trans (le_max_right _ _)
  refine ⟨B,p.interior,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (p.compact h).1,(p.compact h).2,?_⟩
  intro i u l k w hr
  induction hr with
  | @nil i u =>
    let x := (p.site i).place h u
    let γ := fun t : ℝ => x + t • G x
    have h₀ : γ 0 = x := by simp [γ]
    refine ⟨0,γ,le_rfl,by simp,h₀,h₀,?_,.nil h₀⟩
    intro t ht
    rw [le_antisymm ht.2 ht.1,h₀]
    exact ⟨by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const
        (G x)).const_add x),Or.inl (mem_iUnion.mpr ⟨i,(p.site i).place_mem h⟩)⟩
  | @cons j u v w l k hm _ ih =>
    obtain ⟨D,δ,hD,hB,h₁,h₂,hδ,tr⟩ := ih
    obtain ⟨d,f,hd,hd',h₀,h₀',hf⟩ := (p.tube j).lift h hm
    have hK (t) (ht : t ∈ Icc 0 d) : f t ∈ p.interior :=
      Or.inr (mem_iUnion.mpr ⟨j,(hf t ht).2.1⟩)
    obtain ⟨γ,ha,hc,hγ⟩ := join (fun t ht => ⟨(hf t ht).1,hK t ht⟩) hδ
      (h₀'.trans h₁.symm)
    have hdB := hd'.trans (hb j)
    have hs := (ha 0 hd.le).trans h₀
    refine ⟨d+D,γ,add_nonneg hd.le hD,?_,hs,(hc D hD).trans h₂,hγ,
      .cons hm hd hdB hs ((ha d le_rfl).trans h₀') ?_ hc tr⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm d]
      exact add_le_add hB hdB
    · intro t ht
      rw [ha t ht.2]
      exact (hf t ht).2.2

end Network
end Stability.Period.Routing.Chart.Segment
