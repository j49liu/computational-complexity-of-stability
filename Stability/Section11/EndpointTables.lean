import Stability.Section11.EndpointLists

/-! # Converting sparse rational fields to polynomial list codes

One table entry is emitted for each term of each coordinate. Its
vector coefficient vanishes away from that coordinate. Duplicate
exponents and exact cancellations are retained. -/
noncomputable section
namespace Stability.Endpoint.Code
open Plane Pad Power Euler Scalar Numeric

variable {n : ℕ}

private theorem vec_split {α : Type} (w : Fin (n+2) → α) :
    vec (w 0) (w 1) (fun i : Fin n => w i.succ.succ) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  simp [vec]

def exponentCode (d : Fin (n+2) → ℕ) : Multi n :=
  ((d 0,d 1),fun i => d i.succ.succ)

def vectorCode (v : Fin (n+2) → QCode) : VectorCode n :=
  (Encodable.encode (v 0,v 1),fun i => v i.succ.succ)

theorem exponentCode_pr (n : ℕ) : Primrec (exponentCode (n := n)) :=
  ((Primrec.fin_app.comp .id (.const 0)).pair (Primrec.fin_app.comp .id (.const 1))).pair
    (tuple_pr fun i => Primrec.fin_app.comp .id (.const i.succ.succ))

theorem vectorCode_pr (n : ℕ) : Primrec (vectorCode (n := n)) :=
  (Primrec.encode.comp ((Primrec.fin_app.comp .id (.const 0)).pair
    (Primrec.fin_app.comp .id (.const 1)))).pair
      (tuple_pr fun i => Primrec.fin_app.comp .id (.const i.succ.succ))

@[simp] theorem multiVec_exponentCode (d : Fin (n+2) → ℕ) :
    multiVec (exponentCode d) = d := vec_split d

@[simp] theorem column_vectorCode (v : Fin (n+2) → QCode) :
    column (vectorCode v) = v := by
  rw [column,vectorCode,Net.unpack_encode]
  exact vec_split v

def entry (i : Fin (n+2)) (a : Term (n+2)) : Multi n × VectorCode n :=
  (exponentCode a.1,vectorCode (fun j => if i = j then a.2 else natQ 0))

theorem entry_pr (n : ℕ) : Primrec₂ (entry (n := n)) :=
  (((exponentCode_pr n).comp (Primrec.fst.comp .snd)).pair
    ((vectorCode_pr n).comp (tuple_pr fun j =>
      Primrec.ite (Primrec.eq.comp .fst (.const j)) (Primrec.snd.comp .snd) (.const _)))).to₂

def toTable (l : Field (n+2)) : Poly.Table n :=
  (Finset.univ : Finset (Fin (n+2))).toList.flatMap fun i => (l i).map (entry i)

private theorem entries_pr (n : ℕ) :
    Primrec₂ (fun (l : Field (n+2)) (i : Fin (n+2)) => (l i).map (entry i)) := by
  change Primrec (fun z : Field (n+2) × Fin (n+2) => (z.1 z.2).map (entry z.2))
  have h : Primrec (fun z : Field (n+2) × Fin (n+2) => z.1 z.2) := Primrec.fin_app.comp .fst .snd
  exact Primrec.list_map (g := fun (z : Field (n+2) × Fin (n+2)) => entry z.2) h
    ((entry_pr n).comp (Primrec.snd.comp .fst) .snd).to₂

theorem toTable_pr (n : ℕ) : Primrec (toTable (n := n)) := by
  unfold toTable
  exact Primrec.list_flatMap (f := fun _ => Finset.univ.toList)
    (.const _) (entries_pr n)

private theorem row_spec (i j : Fin (n+2)) (l : Row (n+2)) :
    poly (ofTable (l.map (entry i)) j) = if i = j then poly l else 0 := by
  induction l with
  | nil => simp [ofTable]
  | cons a l ih =>
    simp only [ofTable,List.map_cons,cons] at ih ⊢
    rw [ih]
    by_cases h : i = j
    · simp [entry,h]
    simp [entry,h,term,rat,natQ]

@[simp] theorem system_toTable (l : Field (n+2)) :
    system (ofTable (toTable l)) = system l := by
  funext j
  rw [system,toTable,ofTable,List.map_flatMap]
  change poly (Finset.univ.toList.flatMap
    (fun i => ofTable ((l i).map (entry i)) j)) = _
  rw [flat_spec,← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp [row_spec,system]

theorem realizes_toTable (l : Field (n+2)) :
    Realizes (Poly.eval (toTable l)) (sep n).symm (system l) := by
  simpa only [system_toTable] using realization (toTable l)

theorem realizes_encoded (l : Field (n+2)) :
    Realizes (Poly.field n (Poly.encode (toTable l))) (sep n).symm (system l) := by
  rw [Poly.field,Poly.decode_encode]
  exact realizes_toTable l

end Stability.Endpoint.Code
