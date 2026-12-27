import Stability.Section02.Tests

/-! The arithmetic input for the pulse construction. Converting natural
witnesses to unrestricted integers by four squares keeps each fiber finite. -/
noncomputable section
namespace Stability.Rows
open Rates.Universal OAI.SingleFold MvPolynomial

def value (x : Fin 4 → ℤ) : ℕ := ∑ i, (x i).natAbs ^ 2

theorem onto (k : ℕ) : ∃ x, value x = k := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares k
  exact ⟨![a,b,c,d],by simpa [value,Fin.sum_univ_succ,add_assoc] using h⟩

theorem fiber (k : ℕ) : Set.Finite {x | value x = k} := by
  apply (Set.Finite.pi' (fun _ : Fin 4 => Set.finite_Icc (-(k:ℤ)) k)).subset
  intro x hx i
  have hi : (x i).natAbs ^ 2 ≤ k := by
    rw [← show value x = k from hx]
    exact Finset.single_le_sum (f := fun j => (x j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have : (x i).natAbs ≤ k := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hi
  exact ⟨by omega,by omega⟩

abbrev I (m : ℕ) := Option (Option (Fin m))
abbrev Vars (m : ℕ) := Option (Option (I m × Fin 4))
abbrev Input (m : ℕ) := I m → Fin 4 → ℤ

variable {m : ℕ}

def sq (i : I m) : MvPolynomial (Vars m) ℤ :=
  ∑ l, (X (some (some (i,l)))) ^ 2

/-- The first two coordinates are the index and the positive row label. -/
def point (e : ℕ) (j : ℤ) (x : Input m) : Vars m → ℤ
  | none => e
  | some none => j
  | some (some (i,l)) => x i l

def rowPoly (P : MvPolynomial (Fin 3 ⊕ Fin m) ℤ) : MvPolynomial (Vars m) ℤ :=
  let g := Sum.elim ![X none, sq (m := m) none, sq (some none)]
    (fun i : Fin m => sq (some (some i)))
  (X (some none) - (sq none + 1)) ^ 2 + (bind₁ g P) ^ 2

def inputs (x : Input m) (i : I m) := value (x i)

theorem sq_eval (e : ℕ) (j : ℤ) (x : Input m) (i : I m) :
    eval (point e j x) (sq i) = inputs x i := by
  simp [sq,inputs,value,point]

theorem row_eval (P : MvPolynomial (Fin 3 ⊕ Fin m) ℤ) (e : ℕ) (j : ℤ) (x : Input m) :
    eval (point e j x) (rowPoly P) = 0 ↔
      j = (inputs x none : ℤ) + 1 ∧
      evalNat P ![e,inputs x none,inputs x (some none)]
        (fun i => inputs x (some (some i))) = 0 := by
  let g := Sum.elim ![X none, sq (m := m) none, sq (some none)]
    (fun i : Fin m => sq (some (some i)))
  have he : eval (point e j x) (bind₁ g P) =
      evalNat P ![e,inputs x none,inputs x (some none)]
        (fun i => inputs x (some (some i))) := by
    change eval₂Hom (RingHom.id ℤ) (point e j x) (bind₁ g P) = _
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval (point e j x) (g i)) P = eval _ P
    congr 2
    funext i
    cases i with
    | inl k => fin_cases k <;> simp [g,sq_eval,point]
    | inr k => simp [g,sq_eval]
  change eval _ ((X (some none) - (sq none + 1)) ^ 2 + (bind₁ g P) ^ 2) = 0 ↔ _
  rw [map_add,map_pow,map_pow,map_sub,map_add,map_one,eval_X,sq_eval,he]
  change (j - _) ^ 2 + _ ^ 2 = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

def roots (P : MvPolynomial (Vars m) ℤ) (e : ℕ) (j : ℤ) :=
  {x : Input m | eval (point e j x) P = 0}

def relation := {a : Fin 3 → ℕ | U (a 0) (Nat.pair (a 1) (a 2))}

theorem relation_re : REPred (fun a => a ∈ relation) := by
  have h : Primrec (fun a : Fin 3 → ℕ => (a 0,Nat.pair (a 1) (a 2))) :=
    (Primrec.fin_app.comp .id (.const 0)).pair (Primrec₂.natPair.comp
      (Primrec.fin_app.comp .id (.const 1)) (Primrec.fin_app.comp .id (.const 2)))
  have hu : REPred (fun a : ℕ × ℕ => U a.1 a.2) := enumerable
  have hr := Partrec.comp hu h.to_comp
  exact hr

variable {P : MvPolynomial (Fin 3 ⊕ Fin m) ℤ}

theorem label {e : ℕ} {j : ℤ} {x : Input m}
    (hx : x ∈ roots (rowPoly P) e j) : j = (inputs x none : ℤ) + 1 :=
  ((row_eval P e j x).mp hx).1

theorem spec {j e : ℕ} {x : Input m} :
    x ∈ roots (rowPoly P) e (j+1) ↔
    inputs x none = j ∧ evalNat P ![e,j,inputs x (some none)]
      (fun i => inputs x (some (some i))) = 0 := by
  rw [roots,Set.mem_ofPred_eq,row_eval]
  simp only [add_left_inj,Nat.cast_inj,eq_comm (a := j)]
  exact and_congr_right fun h => by rw [h]

def column (x : Input m) := inputs x (some none)

theorem image (hp : Represents P relation) (e j : ℕ) :
    column '' roots (rowPoly P) e (j+1) = {k | U e (Nat.pair j k)} := by
  ext k
  change _ ↔ ![e,j,k] ∈ relation
  rw [(hp _).1]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(spec.mp hx).2⟩
  rintro ⟨w,hw⟩
  let a : I m → ℕ := fun u => Option.elim u j (fun t => Option.elim t k w)
  choose x hx using fun i => onto (a i)
  have ht : inputs x = a := funext hx
  refine ⟨x,spec.mpr ?_,by rw [column,ht]; rfl⟩
  rw [ht]
  exact ⟨rfl,hw⟩

theorem finite_iff (hp : Represents P relation) (e j : ℕ) :
    (roots (rowPoly P) e (j+1)).Finite ↔ Set.Finite {k | U e (Nat.pair j k)} := by
  rw [← image hp e j]
  refine ⟨fun h => h.image _,fun h => Set.Finite.of_finite_fibers column h ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply (Set.Finite.pi' (fun i => fiber (inputs x i))).subset
  rintro y ⟨hy,hc⟩ i
  change inputs y i = inputs x i
  change inputs y (some none) = inputs x (some none) at hc
  obtain ⟨h₁,h₂⟩ := spec.mp hx
  obtain ⟨h₃,h₄⟩ := spec.mp hy
  rw [hc] at h₄
  rcases i with _|(_|l)
  · exact h₃.trans h₁.symm
  · exact hc
  exact congrFun ((hp _).2 _ _ h₄ h₂) l

/-- A single integer polynomial for all indices e. The first coordinate
after e is the actual positive label used by the pulse. -/
theorem polynomial : ∃ m, ∃ P : MvPolynomial (Vars m) ℤ,
    (∀ e j x, x ∈ roots P e j → 0 < j) ∧
    (∀ e j : ℕ, column '' roots P e (j+1) = {k | U e (Nat.pair j k)}) ∧
    ∀ e, FiniteRows e ↔ ∀ j : ℕ, (roots P e (j+1)).Finite := by
  obtain ⟨m,_,P,hp⟩ := OAI.SingleFold.main 3 (by decide) relation relation_re
  refine ⟨m,rowPoly P,?_,image hp,fun e => forall_congr' fun j => (finite_iff hp e j).symm⟩
  intro e j x hx
  rw [label hx]
  positivity

end Stability.Rows
