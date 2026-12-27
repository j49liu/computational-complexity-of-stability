import Stability.Section06.PeriodSegmentTicker

/-! # A single open cover for all six cuts -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

theorem separate {J : Type} [Finite J] {D G : J → Set U} {E : Set U}
    (hd : ∀ j, IsClosed (D j)) (hg : ∀ j, IsOpen (G j)) (he : IsClosed E)
    (hs : ∀ j, D j ⊆ G j) (ha : Pairwise fun j k => Disjoint (D j) (D k))
    (hb : ∀ j, Disjoint (D j) E) :
    ∃ A : J → Set U, (∀ j, IsOpen (A j)) ∧ (∀ j, D j ⊆ A j) ∧ (∀ j, A j ⊆ G j) ∧
      (Pairwise fun j k => Disjoint (A j) (A k)) ∧ ∀ j, closure (A j) ⊆ Eᶜ := by
  let others (B : J → Set U) (j : J) := ⋃ k : {k // k ≠ j}, B k.val
  have closed (B : J → Set U) (hB : ∀ j, IsClosed (B j)) (j : J) :
      IsClosed (others B j) := isClosed_iUnion_of_finite fun k => hB k.val
  have cont (j : J) : D j ⊆ G j ∩ Eᶜ ∩ (others D j)ᶜ := by
    refine fun x hx => ⟨⟨hs j hx,disjoint_left.mp (hb j) hx⟩,?_⟩
    intro hn
    obtain ⟨k,hk⟩ := mem_iUnion.mp hn
    exact disjoint_left.mp (ha k.property) hk hx
  choose W hw h₁ h₂ using fun j => normal_exists_closure_subset (hd j)
    (((hg j).inter he.isOpen_compl).inter (closed D hd j).isOpen_compl) (cont j)
  let A (j : J) := W j ∩ (others (fun k => closure (W k)) j)ᶜ
  have hh (j : J) : closure (A j) ⊆ G j ∩ Eᶜ :=
    (closure_mono inter_subset_left).trans ((h₂ j).trans inter_subset_left)
  refine ⟨A,fun j => (hw j).inter (closed _ (fun _ => isClosed_closure) j).isOpen_compl,
    ?_,fun j x hx => (hh j (subset_closure hx)).1,?_,fun j x hx => (hh j hx).2⟩
  · intro j x hx
    refine ⟨h₁ j hx,?_⟩
    intro hn
    obtain ⟨k,hk⟩ := mem_iUnion.mp hn
    exact (h₂ k.val hk).2 (mem_iUnion.mpr ⟨⟨j,k.property.symm⟩,hx⟩)
  intro j k hne
  exact disjoint_left.mpr fun _ hx hy =>
    hx.2 (mem_iUnion.mpr ⟨⟨k,hne.symm⟩,subset_closure hy.1⟩)

theorem Installed.cover (h : v.Installed s r X Y) (hi : v.Isolated)
    (hw : Width b (rho^m) η) :
    ∃ (V : Set U) (A : WireEdge p → Set U), IsOpen V ∧ (∀ j, IsOpen (A j)) ∧
      (∀ q ∈ V, r q = basepoint x y) ∧
      (∀ j, ∀ q ∈ A j, r q = (word s (script p f m j) (ticker q)).1) ∧
      (Pairwise fun j k => Disjoint (A j) (A k)) ∧
      (∀ j, ∀ q ∈ A j, q ∈ V → ticker q ∉ Icc (1/4:ℝ) (3/4)) ∧
      v.work v.rooms ⊆ V ∪ ⋃ j, A j := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  obtain ⟨A,ha,hs,hg,hp,hc⟩ := separate (D := v.run)
    (fun j => (v.compact_pieces j isCompact_Icc).isClosed)
    (fun _ => isOpen_interior) v.closed_rest h.tubes.runs v.separate_run (hi.excludes hw)
  let V := interior {q | r q = basepoint x y} ∩ (bandᶜ ∪ (⋃ j, closure (A j))ᶜ)
  have ho : IsClosed band := isClosed_Icc.preimage ticker_cont
  refine ⟨V,A,isOpen_interior.inter (ho.isOpen_compl.union
    (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl),ha,
    fun q hq => interior_subset (a := q) hq.1,fun j q hq => interior_subset (a := q) (hg j hq),hp,?_,?_⟩
  · intro j q hq hv ht
    exact hv.2.elim (fun hn => hn ht) (fun hn => hn (mem_iUnion.mpr ⟨j,subset_closure hq⟩))
  intro q hq
  by_cases hn : ∃ j, q ∈ v.run j
  · obtain ⟨j,hj⟩ := hn
    exact Or.inr (mem_iUnion.mpr ⟨j,hs j hj⟩)
  obtain ⟨h₁,h₂⟩ := h.pause hq (not_exists.mp hn)
  refine Or.inl ⟨h₁,h₂.imp_right ?_⟩
  intro hr hc'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hc'
  exact hc j hj hr

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
