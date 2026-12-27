import Stability.Section11.QELine
import Stability.Section11.SturmJumps

/-! Find each specialized degree and both signs at infinity using
only finitely many tests of polynomial coefficients. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial
namespace Line

def scan (p : Line) (l : List ℕ) : Cases ℕ :=
  l.foldr (fun k b => bind b fun d =>
    bind (ask (row p k)) fun s => ret (if s = 0 then d else max k d)) (ret 0)

def degree (p : Line) := scan p (List.range (height p + 1))

abbrev Tip := ℕ × ℤ

def tip (p : Line) : Cases Tip :=
  bind (degree p) fun d => bind (ask (row p d)) fun s => ret (d,s)

def info (p : ℝ[X]) : Tip := (p.natDegree,topSign p)

def bottom (a : Tip) := a.2 * (-1 : ℤ)^a.1

theorem scan_spec (ρ : Env) (p : Line) (l : List ℕ) :
    Gives ρ (scan p l) (fun d => d ≤ (poly ρ p).natDegree ∧
      ∀ k ∈ l, (poly ρ p).coeff k ≠ 0 → k ≤ d) := by
  induction l with
  | nil => exact .ret ⟨Nat.zero_le _,by simp⟩
  | cons k l ih =>
    unfold scan
    rw [List.foldr_cons]
    apply ih.bind
    rintro d ⟨hd,hl⟩
    apply (asks ρ (row p k)).bind
    rintro _ rfl
    rw [row_spec]
    apply Gives.ret
    split
    · rename_i h
      rw [sign_zero] at h
      exact ⟨hd,by simpa [h] using hl⟩
    · rename_i h
      simp only [sign_zero] at h
      exact ⟨max_le (le_natDegree_of_ne_zero h) hd, by
        intro i hi hh
        rcases List.mem_cons.mp hi with rfl|hi
        · exact le_max_left _ _
        · exact (hl i hi hh).trans (le_max_right _ _)⟩

theorem degree_spec (ρ : Env) (p : Line) :
    Gives ρ (degree p) (fun d => d = (poly ρ p).natDegree) := by
  apply (scan_spec ρ p _).mono
  rintro d ⟨hd,h⟩
  refine le_antisymm hd ?_
  by_cases hp : poly ρ p = 0
  · simp [hp]
  exact h _ (List.mem_range.mpr (Nat.lt_succ_of_le (height_bound ρ p)))
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)

theorem tip_spec (ρ : Env) (p : Line) :
    Gives ρ (tip p) (fun t => t = info (poly ρ p)) := by
  apply (degree_spec ρ p).bind
  rintro _ rfl
  apply (asks ρ _).bind
  rintro _ rfl
  exact .ret (by simp [info,topSign])

@[simp] theorem top_zero (p : ℝ[X]) : (info p).2 = 0 ↔ p = 0 := by
  simp [info,topSign]

@[simp] theorem bottom_info (p : ℝ[X]) : bottom (info p) = botSign p := by
  simp only [bottom,info,topSign,botSign,sgn_mul,sgn_pow,sgn_neg (by norm_num : (-1:ℝ) < 0)]

theorem scan_pr : Primrec₂ scan := by
  apply Primrec.list_foldr (h := fun (z : Line × List ℕ) (t : ℕ × Cases ℕ) =>
    bind t.2 fun d => bind (ask (row z.1 t.1)) fun s =>
      ret (if s = 0 then d else max t.1 d)) .snd (.const _)
  refine Primrec.to₂ (bind_pr (f := fun (z : (Line × List ℕ) × ℕ × Cases ℕ) d =>
    bind (ask (row z.1.1 z.2.1)) fun s => ret (if s = 0 then d else max z.2.1 d))
    (Primrec.snd.comp .snd) ?_)
  refine Primrec.to₂ (bind_pr (f := fun (z : ((Line × List ℕ) × ℕ × Cases ℕ) × ℕ) s =>
    ret (if s = 0 then z.2 else max z.1.2.1 z.2))
    (ask_pr.comp (row_pr.comp (Primrec.fst.comp (Primrec.fst.comp .fst))
      (Primrec.fst.comp (Primrec.snd.comp .fst)))) ?_)
  have hd := Primrec.snd (α := (Line × List ℕ) × ℕ × Cases ℕ) (β := ℕ)
  exact (ret_pr.comp (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (hd.comp .fst)
    (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst)))
      (hd.comp .fst)))).to₂

theorem degree_pr : Primrec degree :=
  scan_pr.comp .id (Primrec.list_range.comp (Primrec.succ.comp height_pr))

theorem tip_pr : Primrec tip :=
  bind_pr (f := fun p d => bind (ask (row p d)) fun s => ret (d,s)) degree_pr
    (bind_pr (f := fun z s => ret (z.2,s)) (ask_pr.comp (row_pr.comp .fst .snd))
      (ret_pr.comp ((Primrec.snd.comp .fst).pair .snd)).to₂).to₂

end Line

end Stability.QE
