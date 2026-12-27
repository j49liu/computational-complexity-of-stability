import Stability.Section03.Rows
import Stability.Section08.Base

/-! # Positive witnesses for the homogeneous LS reduction

One coordinate records the positive label of the represented integer.
The other coordinates occur in pairs whose differences supply the
integer witnesses of Section 3. This permits strictly positive choices
for every coordinate without imposing positivity on arbitrary zeros. -/

noncomputable section
namespace Stability.Uniform.Positive
open MvPolynomial Rates.Universal Plane OAI.SingleFold

variable {k r : ℕ}

structure Entries (j : Fin k) (P : ℕ → MvPolynomial (Fin k) ℤ) : Prop where
  sound : ∀ e m, gridValue (P e) m = 0 → ∃ n, U e n ∧ m j = n+1
  positive : ∀ e n, U e n → ∃ m, gridValue (P e) m = 0 ∧ m j = n+1 ∧ ∀ i, 0 < m i

variable {P : ℕ → MvPolynomial (Fin k) ℤ} {j : Fin k}

theorem Entries.bounded (h : Entries j P) (e : ℕ) :
    (∃ N : ℕ, ∀ m, gridValue (P e) m = 0 → m j ≤ N) ↔ Index.FiniteSection e := by
  constructor
  · rintro ⟨N, hN⟩
    apply (Set.finite_Iic N).subset
    intro n hn
    obtain ⟨m, hm, he, _⟩ := h.positive e n hn
    exact (Nat.le_succ n).trans (he.symm.trans_le (hN m hm))
  intro hf
  obtain ⟨N, hN⟩ := Set.Finite.bddAbove hf
  refine ⟨N+1, fun m hm => ?_⟩
  obtain ⟨n, hn, he⟩ := h.sound e m hm
  exact he.trans_le (Nat.succ_le_succ (hN hn))

theorem Entries.unbounded (h : Entries j P) {e : ℕ} (he : ¬ Index.FiniteSection e)
    (N : ℕ) : ∃ m, gridValue (P e) m = 0 ∧ N < m j ∧ ∀ i, 0 < m i := by
  have hh := mt (h.bounded e).mp he
  push Not at hh
  obtain ⟨m, hm, hl⟩ := hh N
  obtain ⟨n, hn, hj⟩ := h.sound e m hm
  obtain ⟨p, hp, he, hpos⟩ := h.positive e n hn
  exact ⟨p, hp, by rw [he, ← hj]; exact hl, hpos⟩

/-- The extra row coordinate in the representation is immaterial. -/
def relation := {a : Fin 3 → ℕ | U (a 0) (a 1)}

theorem relation_re : REPred (fun a => a ∈ relation) := by
  have hp : Primrec (fun a : Fin 3 → ℕ => (a 0, a 1)) :=
    (Primrec.fin_app.comp .id (.const 0)).pair (Primrec.fin_app.comp .id (.const 1))
  have hu : REPred (fun a : ℕ × ℕ => U a.1 a.2) := enumerable
  have hr := Partrec.comp hu hp.to_comp
  exact hr

abbrev Axis (r : ℕ) := Option ((Rows.I r × Fin 4) × Bool)

def subst (b : Axis r ≃ Fin k) (e : ℕ) : Rows.Vars r → MvPolynomial (Fin k) ℤ
  | none => C e
  | some none => X (b none)
  | some (some q) => X (b (some (q, true))) - X (b (some (q, false)))

def extract (b : Axis r ≃ Fin k) (m : Fin k → ℕ) : Rows.Input r :=
  fun i l => (m (b (some ((i,l), true))) : ℤ) - m (b (some ((i,l), false)))

def record (n : ℕ) (x : Rows.Input r) : Axis r → ℕ
  | none => n + 1
  | some ((i,l), true) => (x i l).toNat + 1
  | some ((i,l), false) => (-x i l).toNat + 1

theorem record_positive (n : ℕ) (x : Rows.Input r) (i : Axis r) : 0 < record n x i := by
  rcases i with _ | ⟨⟨u, l⟩, _ | _⟩ <;> exact Nat.succ_pos _

theorem extract_record (b : Axis r ≃ Fin k) (n : ℕ) (x : Rows.Input r) :
    extract b (record n x ∘ b.symm) = x := by
  funext i l
  simp only [extract, Function.comp_apply, Equiv.symm_apply_apply, record,
    Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  exact Int.toNat_sub_toNat_neg _

def family (b : Axis r ≃ Fin k) (Q : MvPolynomial (Rows.Vars r) ℤ) (e : ℕ) :=
  bind₁ (subst b e) Q

theorem family_grid (b : Axis r ≃ Fin k) (Q : MvPolynomial (Rows.Vars r) ℤ)
    (e : ℕ) (m : Fin k → ℕ) :
    gridValue (family b Q e) m = eval (Rows.point e (m (b none)) (extract b m)) Q := by
  change eval₂Hom (RingHom.id ℤ) (fun i => (m i : ℤ)) (bind₁ (subst b e) Q) = _
  rw [eval₂Hom_bind₁]
  change eval (fun i => eval (fun l => (m l : ℤ)) (subst b e i)) Q = _
  congr 2
  funext i
  rcases i with _ | _ | ⟨a, l⟩ <;> simp [subst, Rows.point, extract]

theorem entries {Q : MvPolynomial (Fin 3 ⊕ Fin r) ℤ} (hq : Represents Q relation)
    (b : Axis r ≃ Fin k) : Entries (b none) (family b (Rows.rowPoly Q)) := by
  constructor
  · intro e m hm
    rw [family_grid, Rows.row_eval] at hm
    refine ⟨Rows.inputs (extract b m) none, ?_, by exact_mod_cast hm.1⟩
    exact (hq ![e, Rows.inputs (extract b m) none, Rows.inputs (extract b m) (some none)]).1.mpr
      ⟨_, hm.2⟩
  intro e n hn
  obtain ⟨w, hw⟩ := (hq ![e,n,0]).1.mp hn
  let a : Rows.I r → ℕ := fun i => Option.elim i n (fun u => Option.elim u 0 w)
  choose x hx using fun i => Rows.onto (a i)
  have ha : Rows.inputs x = a := funext hx
  refine ⟨record n x ∘ b.symm, ?_, by simp [record], fun i => record_positive n x _⟩
  rw [family_grid, extract_record, Rows.row_eval, ha]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, record, Nat.cast_add, Nat.cast_one]
  exact ⟨rfl, hw⟩

end Stability.Uniform.Positive
