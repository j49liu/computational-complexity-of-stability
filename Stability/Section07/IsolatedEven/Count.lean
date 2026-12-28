import Stability.Section07.IsolatedEven.Cell

/-!
# Parity of signed labelings

The standard coordinate labeling has count one by induction on faces.
An even labeling has count zero by pairing opposite facets.
-/

namespace Stability.EvenLS
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def score (I : List ι) (n : ℕ) (f : Co (Vec ι)) :=
  oct I (pull vertex (refineCo avg n f))

theorem on_cell {l : List (Label ι)} (hl : (l.map Prod.fst).Nodup) (n : ℕ)
    {f g : Co (Vec ι)} (h : ∀ m : List (Vec ι), (∀ x ∈ m, x ∈ cell l) → f m = g m) :
    refineCo avg n f (l.map vertex) = refineCo avg n g (l.map vertex) := by
  refine refine_congr (q:=1) n (cell_convex hl) ?_ (vertex_mesh l) (by norm_num)
    zero_le_one le_rfl (by simp) (fun m hm _ => h _ hm)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact vertex_mem hv

theorem score_even {I : List ι} (hi : I ≠ []) (n : ℕ)
    {a : Vec ι → Label ι} (ha : ∀ x, a (-x) = a x) (w : Co (Label ι)) :
    score I n (pull a w) = 0 := by
  apply oct_even hi
  ext l
  have he : pull (fun x : Vec ι => -x) (pull a w) = pull a w := by
    ext m
    simp [pull, Function.comp_def,ha]
  have hc := refine_map avg (@avg_neg (Vec ι) _ _) n (pull a w)
  rw [he] at hc
  change refineCo avg n (pull a w) ((l.map flip).map vertex) =
    refineCo avg n (pull a w) (l.map vertex)
  rw [show (l.map flip).map vertex = (l.map vertex).map (fun x => -x) by
    simp [Function.comp_def,vertex_flip]]
  exact congrFun hc _

variable [Nonempty ι]

theorem missing_cell {l : List (Label ι)} (hl : (l.map Prod.fst).Nodup) (n : ℕ)
    {s : Finset (Label ι)} {u : Label ι} (hu : u ∈ s) (ha : u ∉ l) :
    refineCo avg n (pull tag (hit s)) (l.map vertex) = 0 := by
  have h : refineCo avg n (pull tag (hit s)) (l.map vertex) =
      refineCo avg n 0 (l.map vertex) := by
    apply on_cell hl
    intro m hm
    apply hit_missing hu
    intro hmem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
    exact ha (tag_mem (hm _ hx))
  simpa using h

theorem positive_face {I : List ι} (hI : I.Nodup) (n : ℕ) :
    refineCo avg n (pull tag (hit (target I))) ((I.map plus).map vertex) = 1 := by
  induction I with
  | nil => rw [List.map_nil,List.map_nil,refine_nil]; simp [pull,hit,target]
  | cons i I ih =>
    have hnd : (((i::I).map plus).map Prod.fst).Nodup := by
      simpa [Function.comp_def,plus] using hI
    obtain ⟨hi,hI⟩ := List.nodup_cons.mp hI
    have eq : refineCo avg n (pull tag (hit (target (i::I)))) (((i::I).map plus).map vertex) =
        refineCo avg n (pull tag (bd (hit (target I)))) (((i::I).map plus).map vertex) := by
      apply on_cell hnd
      intro m hm
      have hm' : plus i ∈ target (i::I) := by simp [target]
      have hmem : ∀ v ∈ m.map tag, v ∈ target (i::I) := by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact List.mem_toFinset.mpr (tag_mem (hm x hx))
      have hdel : (target (i::I)).erase (plus i) = target I := by
        simp only [target,List.map_cons,List.toFinset_cons]
        apply Finset.erase_insert
        simp [plus,hi]
      have h := bd_erase hm' hmem
      rw [hdel] at h
      exact h.symm
    rw [eq,pull_bd,refine_bd,List.map_cons,List.map_cons,bd_cons,ih hI]
    suffices bd (cone (vertex (plus i)) (refineCo avg n (pull tag (hit (target I)))))
        ((I.map plus).map vertex) = 0 by rw [this,add_zero]
    rw [← Pi.zero_apply (M := fun _ : List (Vec ι) => Bit) ((I.map plus).map vertex),← bd_zero]
    apply bd_congr
    intro m hm hlen
    obtain ⟨l,hl,rfl⟩ := List.sublist_map_iff.mp hm
    obtain ⟨J,hJ,rfl⟩ := List.sublist_map_iff.mp hl
    have hsub : ¬ I ⊆ J := by
      intro hs
      simp only [List.length_map] at hlen
      have := hI.length_le_of_subset hs
      omega
    rw [List.subset_def] at hsub
    push Not at hsub
    obtain ⟨j,hj,hj'⟩ := hsub
    have hsmall : (((i::J).map plus).map Prod.fst).Nodup := by
      have hh := (hJ.cons_cons i).map plus
      exact hnd.sublist (hh.map _)
    have hne : i ≠ j := by rintro rfl; contradiction
    exact missing_cell hsmall n (s:=target I)
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=plus) hj))
      (by simp [plus,hne.symm,hj'])

theorem score_identity {I : List ι} (hI : I.Nodup) (n : ℕ) :
    score I n (pull tag (hit (target I))) = 1 := by
  unfold score
  rw [oct_pos]
  · exact positive_face hI n
  intro l hl j hj
  have hnd : (l.map Prod.fst).Nodup := hl.symm ▸ hI
  have ht : plus j ∈ target I := by
    apply List.mem_toFinset.mpr
    rw [←hl]
    exact List.mem_map_of_mem (List.mem_map_of_mem hj)
  exact missing_cell hnd n ht (no_flip hnd hj)

end
end Stability.EvenLS
