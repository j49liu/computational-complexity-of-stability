import Stability.Section11.QEScale

/-! A bounded loop for remainders up to a positive constant. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial

namespace Line

def reduce (p q : Line) (i j : ℕ) : Line :=
  times (single 0 (mul (row q j) (row q j))) p ++
  times (single (i-j) (neg (mul (row p i) (row q j)))) q

def advance (q p : Line) : Cases Line :=
  bind (tip p) fun a => bind (tip q) fun b =>
    ret (if a.2 = 0 ∨ b.2 = 0 ∨ a.1 < b.1 then p else reduce p q a.1 b.1)

def remainder (p q : Line) := run (advance q) (height p + 1) p

theorem poly_reduce (ρ : Env) (p q : Line) :
    poly ρ (reduce p q (poly ρ p).natDegree (poly ρ q).natDegree) =
      cancel (poly ρ p) (poly ρ q) := by
  simp only [reduce,poly_add,poly_times,poly_single,read_neg,read_mul,row_spec,coeff_natDegree,
    pow_zero,mul_one,map_neg,neg_mul,cancel,sq,sub_eq_add_neg]

theorem advance_spec (ρ : Env) (q p : Line) :
    Gives ρ (advance q p) (fun r => Scale (poly ρ r % poly ρ q) (poly ρ p % poly ρ q) ∧
      (poly ρ r % poly ρ q ≠ poly ρ r →
        poly ρ r ≠ 0 ∧ (poly ρ r).natDegree < (poly ρ p).natDegree)) := by
  apply (tip_spec ρ p).bind
  rintro _ rfl
  apply (tip_spec ρ q).bind
  rintro _ rfl
  apply Gives.ret
  split
  · rename_i h
    refine ⟨Scale.refl _,fun hn => (hn ?_).elim⟩
    rcases h with ha|hb|hd
    · simp [(top_zero _).mp ha]
    · simp [(top_zero _).mp hb]
    · change (poly ρ p).natDegree < (poly ρ q).natDegree at hd
      have hv : poly ρ q ≠ 0 := by intro he; simp [he] at hd
      exact (Polynomial.mod_eq_self_iff hv).mpr (degree_lt_degree hd)
  rename_i h
  simp only [top_zero,not_or,not_lt] at h
  change poly ρ p ≠ 0 ∧ poly ρ q ≠ 0 ∧ (poly ρ q).natDegree ≤ (poly ρ p).natDegree at h
  simp only [info,poly_reduce]
  refine ⟨cancel_scale _ h.2.1,fun hn => ?_⟩
  have hz : cancel (poly ρ p) (poly ρ q) ≠ 0 := by intro hv; simp [hv] at hn
  exact ⟨hz,natDegree_lt_natDegree hz (cancel_lt h.1 h.2.1 h.2.2)⟩

theorem remainder_spec (ρ : Env) (p q : Line) :
    Gives ρ (remainder p q) (fun r => Scale (poly ρ r) (poly ρ p % poly ρ q)) := by
  let T : ℕ → Line → Prop := fun j r =>
    Scale (poly ρ r % poly ρ q) (poly ρ p % poly ρ q) ∧
    (poly ρ r % poly ρ q ≠ poly ρ r → (poly ρ r).natDegree + j ≤ height p)
  have ht : T 0 p := ⟨Scale.refl _,fun _ => height_bound ρ p⟩
  have hs (j : ℕ) (_hj : j < height p + 1) (r : Line) (hr : T j r) :
      Gives ρ (advance q r) (T (j+1)) := by
    apply (advance_spec ρ q r).mono
    rintro u ⟨hu,h⟩
    refine ⟨hu.trans hr.1,fun hn => ?_⟩
    have hd := (h hn).2
    have hv : poly ρ r % poly ρ q ≠ poly ρ r := by
      intro he
      have hh := (h hn).1
      by_cases hv : poly ρ q = 0
      · simp [hv] at hn
      have hd' := (Polynomial.mod_eq_self_iff hv).mp he
      exact hn ((Polynomial.mod_eq_self_iff hv).mpr ((degree_lt_degree hd).trans hd'))
    have := hr.2 hv
    omega
  apply (run_preserves _ ht hs).mono
  rintro r ⟨h,hd⟩
  have he : poly ρ r % poly ρ q = poly ρ r := by
    by_contra hn
    have := hd hn
    omega
  rwa [he] at h

theorem reduce_pr {α : Type} [Primcodable α] {p q : α → Line} {i j : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => reduce (p z) (q z) (i z) (j z)) := by
  have hb := row_pr.comp hq hj
  exact Primrec.list_append.comp
    (times_pr.comp (single_pr.comp (.const 0) (mul_pr.comp hb hb)) hp)
    (times_pr.comp (single_pr.comp (Primrec.nat_sub.comp hi hj)
      (neg_pr.comp (mul_pr.comp (row_pr.comp hp hi) hb))) hq)

theorem advance_pr : Primrec₂ advance := by
  change Primrec (fun z : Line × Line => advance z.1 z.2)
  unfold advance
  refine bind_pr (c := fun z : Line × Line => tip z.2) (f := fun (z : Line × Line) (a : Tip) => bind (tip z.1) fun b =>
    ret (if a.2 = 0 ∨ b.2 = 0 ∨ a.1 < b.1 then z.2 else reduce z.2 z.1 a.1 b.1))
    (tip_pr.comp .snd) ?_
  refine Primrec.to₂ (bind_pr (c := fun z : (Line × Line) × Tip => tip z.1.1)
    (f := fun (z : (Line × Line) × Tip) (b : Tip) =>
    ret (if z.2.2 = 0 ∨ b.2 = 0 ∨ z.2.1 < b.1 then z.1.2
      else reduce z.1.2 z.1.1 z.2.1 b.1)) (tip_pr.comp (Primrec.fst.comp .fst)) ?_)
  have hx := Primrec.fst (α := (Line × Line) × Tip) (β := Tip)
  have hp := Primrec.snd.comp (Primrec.fst.comp hx)
  have hq := Primrec.fst.comp (Primrec.fst.comp hx)
  have ha := Primrec.snd.comp hx
  have hi := Primrec.fst.comp ha
  have hj := Primrec.fst.comp (Primrec.snd (α := (Line × Line) × Tip) (β := Tip))
  exact (ret_pr.comp (Primrec.ite
    ((Primrec.eq.comp (Primrec.snd.comp ha) (.const 0)).or
      ((Primrec.eq.comp (Primrec.snd.comp .snd) (.const 0)).or (Primrec.nat_lt.comp hi hj)))
    hp (reduce_pr hp hq hi hj))).to₂

theorem remainder_pr : Primrec₂ remainder :=
  run_pr (f := fun z : Line × Line => advance z.2)
    (advance_pr.comp (Primrec.snd.comp .fst) .snd).to₂
    (Primrec.succ.comp (height_pr.comp .fst)) .fst

end Line

end Stability.QE
