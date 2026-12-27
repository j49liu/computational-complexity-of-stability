import Stability.Section11.EndpointLists

/-! A total computable search for a rational ideal membership witness.
This search needs no decision procedure for the reals. -/
noncomputable section
namespace Stability.Endpoint.Code
open Plane Pad Power Euler Scalar Numeric

variable {m : ℕ}

def atDegree (l : Row m) (d : Fin m → ℕ) :=
  l.foldr (fun a b => if a.1 = d then addQ a.2 b else b) (natQ 0)

theorem atDegree_pr (m : ℕ) : Primrec₂ (atDegree (m := m)) := by
  change Primrec (fun z : Row m × (Fin m → ℕ) => atDegree z.1 z.2)
  refine Primrec.list_foldr (h := fun (z : Row m × (Fin m → ℕ)) (p : Term m × QCode) =>
    if p.1.1 = z.2 then addQ p.1.2 p.2 else p.2) .fst (.const _) ?_
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
    (Primrec.snd.comp .fst)) (addQ_pr.comp (Primrec.snd.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)) (Primrec.snd.comp .snd)).to₂

@[simp] theorem rat_add (a b : QCode) : rat (addQ a b) = rat a + rat b := by
  apply Rat.cast_injective (α := ℝ)
  simp

theorem coeff_spec (l : Row m) (d : Fin m → ℕ) :
    (poly l).coeff (Finsupp.equivFunOnFinite.symm d) = rat (atDegree l d) := by
  induction l with
  | nil => simp [rat,atDegree,natQ]
  | cons a l ih =>
    simp only [cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih]
    by_cases h : a.1 = d
    · simp [term,atDegree,MvPolynomial.coeff_monomial,h]
    simp [term,atDegree,MvPolynomial.coeff_monomial,h]

theorem outside (l : Row m) (d : Fin m → ℕ) (h : ∀ a ∈ l, a.1 ≠ d) :
    atDegree l d = natQ 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (if a.1 = d then _ else atDegree l d) = _
    rw [ite_eq_right (h a (by simp)),ih (fun b hb => h b (by simp [hb]))]

private theorem rational_eq : PrimrecRel (fun a b : QCode => rat a = rat b) := by
  apply ((ltQ_pr.comp (Primrec.fst (α := QCode) (β := QCode)) .snd).not.and
    (ltQ_pr.comp .snd .fst).not).of_eq
  intro z
  change (¬ ltQ z.1 z.2) ∧ (¬ ltQ z.2 z.1) ↔ rat z.1 = rat z.2
  rw [ltQ_iff,ltQ_iff,not_lt,not_lt,le_antisymm_iff]
  simp only [← rat_cast,Rat.cast_le]
  exact and_comm

theorem equal_pr (m : ℕ) : PrimrecRel (fun l r : Row m => poly l = poly r) := by
  have hp : PrimrecRel (fun a : Term m => fun z : Row m × Row m =>
      rat (atDegree z.1 a.1) = rat (atDegree z.2 a.1)) :=
    rational_eq.comp ((atDegree_pr m).comp (Primrec.fst.comp .snd) (Primrec.fst.comp .fst))
      ((atDegree_pr m).comp (Primrec.snd.comp .snd) (Primrec.fst.comp .fst))
  apply (hp.forall_mem_list.comp (Primrec.list_append.comp .fst .snd) .id).of_eq
  rintro ⟨l,r⟩
  change (∀ a ∈ l ++ r, rat (atDegree l a.1) = rat (atDegree r a.1)) ↔ poly l = poly r
  constructor
  · intro h
    apply MvPolynomial.ext
    intro v
    obtain ⟨d,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective v
    rw [coeff_spec,coeff_spec]
    by_cases hh : ∃ a ∈ l ++ r, a.1 = d
    · obtain ⟨a,ha,rfl⟩ := hh
      exact h a ha
    push Not at hh
    rw [outside l d (fun a ha => hh a (List.mem_append_left _ ha)),
      outside r d (fun a ha => hh a (List.mem_append_right _ ha))]
  intro h a _
  rw [← coeff_spec,← coeff_spec,h]

/-- Candidate length and multipliers are encoded together. -/
abbrev Candidate (m : ℕ) := ℕ × List (Row m)

def combination (B : Field m) (c : Candidate m) :=
  (List.range (c.1+1)).flatMap fun i => times (c.2.getD i []) (iterate B (i+1))

def coefficients (c : Candidate m) (i : Fin (c.1+1)) := poly (c.2.getD i.val [])

def Good (B : Field m) (c : Candidate m) :=
  Relation (system B) c.1 (coefficients c)

theorem good_iff (B : Field m) (c : Candidate m) :
    Good B c ↔ poly (combination B c) = poly (iterate B (c.1+2)) := by
  rw [combination,flat_spec,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Finset.sum_range]
  simp only [times_spec,iterate_spec,Good,Relation,coefficients]

theorem good_pr (m : ℕ) : PrimrecRel (Good (m := m)) := by
  have hi := Primrec.fst.comp (Primrec.snd (α := Field m) (β := Candidate m))
  have hc : Primrec₂ (combination (m := m)) := by
    refine Primrec.list_flatMap (g := fun (z : Field m × Candidate m) i =>
      times (z.2.2.getD i []) (iterate z.1 (i+1))) (Primrec.list_range.comp
        (Primrec.succ.comp hi)) ?_
    exact ((times_pr m).comp
      ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd)
      ((iterate_pr m).comp (Primrec.fst.comp .fst) (Primrec.succ.comp .snd))).to₂
  exact ((equal_pr m).comp (hc.comp .fst .snd)
    ((iterate_pr m).comp .fst (Primrec.succ.comp (Primrec.succ.comp hi)))).of_eq
    (fun z => (good_iff z.1 z.2).symm)

theorem exists_good (B : Field m) : ∃ c, Good B c := by
  obtain ⟨k,a,ha⟩ := stabilization (system B)
  choose l hl using fun i => onto (a i)
  let c : Candidate m := (k,List.ofFn l)
  have he : coefficients c = a := by
    funext i
    change poly ((List.ofFn l).getD i.val []) = a i
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]
    exact hl i
  refine ⟨c,?_⟩
  rw [Good,he]
  exact ha

def unpack (m i : ℕ) : Candidate m :=
  (@Encodable.decode (Candidate m) Primcodable.toEncodable i).getD (0,[])

/-- Uniform unbounded search over rational certificates, terminating on
every polynomial input regardless of the dynamical promise. -/
theorem search (m : ℕ) :
    ∃ f : Field m → ℕ, Computable f ∧ ∀ B, ∃ a, Relation (system B) (f B) a := by
  classical
  have hu : Primrec (unpack m) := Primrec.option_getD.comp .decode (.const _)
  let R (B : Field m) (i : ℕ) := Good B (unpack m i)
  have hp : PrimrecRel R := (good_pr m).comp .fst (hu.comp .snd)
  have hex (B : Field m) : ∃ i, R B i := by
    obtain ⟨c,hc⟩ := exists_good B
    refine ⟨@Encodable.encode (Candidate m) Primcodable.toEncodable c,?_⟩
    unfold R
    rw [unpack,@Encodable.encodek (Candidate m) Primcodable.toEncodable]
    exact hc
  have hf := Computable.find (P := R) hp.computablePred hex
  exact ⟨_,Computable.fst.comp (hu.to_comp.comp hf),fun B => ⟨_,Nat.find_spec (hex B)⟩⟩

end Stability.Endpoint.Code
