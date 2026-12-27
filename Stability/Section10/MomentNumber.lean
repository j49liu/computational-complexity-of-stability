import Stability.Section10.MultiIndex

/-! # Numbering moment coordinates by sorted words -/

namespace Stability.Moments.Polynomial.Raw

def locate (L : List (List ℕ)) (w : List ℕ) := L.idxOf w

theorem locate_pr : Primrec₂ locate := by
  change Primrec (fun z : List (List ℕ) × List ℕ => z.1.idxOf z.2)
  rw [lawful_beq_subsingleton (List.instBEq (α := ℕ)) instBEqOfDecidableEq]
  exact (Primrec.list_idxOf (α := List ℕ)).comp .snd .fst

variable {n D : ℕ} {L : List (List ℕ)}

theorem locate_get (h : L.Nodup) (j : Fin L.length) :
    locate L (L.get j) = j.val :=
  h.idxOf_getElem j.val j.isLt

theorem numbering_exists (hl : L.Nodup)
    (hs : ∀ w : List ℕ, w ∈ L ↔ w ≠ [] ∧ w.length ≤ D ∧
      (∀ i ∈ w, i < n) ∧ w.Pairwise (· ≤ ·)) :
    ∃ e : Coord (Fin n) D ≃ Fin L.length,
      ∀ m, (L.get (e m) : Multiset ℕ) = m.val.index.map Fin.val := by
  let S (m : Coord (Fin n) D) := m.val.index.map Fin.val
  let W (m : Coord (Fin n) D) := (S m).sort (· ≤ ·)
  have mem (m) : W m ∈ L := by
    apply (hs _).mpr
    have hlen : (W m).length = m.val.index.card := by
      simp only [W,S,Multiset.length_sort,Multiset.card_map]
    refine ⟨fun hz => m.property (Multiset.card_eq_zero.mp (by rw [← hlen,hz]; rfl)),
      hlen.trans_le m.val.bound,?_,Multiset.pairwise_sort _ _⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hi)
    exact j.isLt
  let f (m : Coord (Fin n) D) : Fin L.length :=
    ⟨locate L (W m),List.idxOf_lt_length_of_mem (mem m)⟩
  have hg (m) : L.get (f m) = W m :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem m))
  have he (m) : (L.get (f m) : Multiset ℕ) = S m := by
    simp only [hg,W,Multiset.sort_eq]
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,he⟩
  · intro x y hx
    have hxy : x.val.index = y.val.index :=
      Multiset.map_injective Fin.val_injective (show S x = S y by rw [← he,← he,hx])
    apply Subtype.ext
    exact (show ∀ a b : Bounded (Fin n) D, a.index = b.index → a = b by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h
      cases h
      rfl) _ _ hxy
  · intro j
    let w := L.get j
    obtain ⟨hw,hD,hn,hp⟩ := (hs w).mp (L.get_mem j)
    let xs : List (Fin n) := w.attach.map fun i => ⟨i.val,hn _ i.property⟩
    have hmap : xs.map Fin.val = w := by simp [xs,Function.comp_def]
    have hem : (xs : Multiset (Fin n)).map Fin.val = (w : Multiset ℕ) := by
      rw [Multiset.map_coe,hmap]
    have hb : (xs : Multiset (Fin n)).card ≤ D := by simpa [xs] using hD
    have hnz : (xs : Multiset (Fin n)) ≠ 0 := by
      intro h
      have hz : (w : Multiset ℕ) = 0 := hem.symm.trans (Multiset.map_eq_zero.mpr h)
      exact hw (by simpa using hz)
    let m : Coord (Fin n) D := ⟨⟨xs,hb⟩,hnz⟩
    have hperm : (L.get (f m)).Perm w := Multiset.coe_eq_coe.mp ((he m).trans hem)
    exact ⟨m,hl.get_inj_iff.mp (hperm.eq_of_pairwise' ((hs _).mp (L.get_mem _)).2.2.2 hp)⟩

/-- Sorting an arbitrary representative finds the same table entry. -/
theorem locate_sorted (hl : L.Nodup) (j : Fin L.length) {w : List ℕ}
    (hp : (L.get j).Pairwise (· ≤ ·))
    (hw : (w : Multiset ℕ) = (L.get j : Multiset ℕ)) :
    locate L w.mergeSort = j.val := by
  have he : w.mergeSort = L.get j := by
    change (w : Multiset ℕ).sort (· ≤ ·) = L.get j
    rw [hw,Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hp
  rw [he,locate_get hl]

theorem length_of_numbering (e : Coord (Fin n) D ≃ Fin L.length) :
    L.length = (n + D).choose D - 1 := by
  simpa only [dimension,Fintype.card_fin] using (Fintype.card_congr e).symm

end Stability.Moments.Polynomial.Raw

