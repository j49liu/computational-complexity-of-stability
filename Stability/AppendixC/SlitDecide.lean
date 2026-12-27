import Stability.AppendixC.SlitUpdate
import Plane.ProbeEither
import Plane.Exact

/-! # Deciding the finite rational search in Appendix C

A polynomial is a finite list of signed rational codes in ascending
order of degree. Trailing zeros and unreduced fractions are allowed.
The two unbounded tests in Settled reduce to the length of this list
because the coefficient matrix is triangular.
-/
namespace Stability.Slit.Interpolation
open Plane Euler Jet Scalar.Numeric Finset

abbrev PolyCode := List QCode

def empty : PolyCode := []

def readCode (P : PolyCode) (m : ℕ) : QCode := P.getD m (natQ 0)

theorem read_pr : Primrec₂ readCode := Primrec.list_getD (natQ 0)

theorem read_comp : Computable (fun z : PolyCode × ℕ => readCode z.1 z.2) :=
  (read_pr.comp .fst .snd).to_comp

def rational (q : QCode) : ℚ := ((q.1 : ℚ) - q.2.1) / (q.2.2 + 1)

private def pack (x : ℚ) : QCode := (x.num.toNat,(-x.num).toNat,x.den-1)

private theorem unpack_pack (x : ℚ) : rational (pack x) = x := by
  have hn : (x.num.toNat : ℚ) - (-x.num).toNat = x.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg x.num
  simp only [rational,pack,hn,Nat.cast_sub (show 1 ≤ x.den from x.den_pos),
    Nat.cast_one,sub_add_cancel,Rat.num_div_den]

noncomputable def read (P : PolyCode) : ℕ →₀ ℚ :=
  ∑ m ∈ range P.length, Finsupp.single m (rational (readCode P m))

theorem read_empty : read empty = 0 := by simp [read,empty]

theorem read_outside {P : PolyCode} {m : ℕ} (hm : P.length ≤ m) : read P m = 0 := by
  rw [read,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i hi
  have : i ≠ m := ne_of_lt ((mem_range.mp hi).trans_le hm)
  simp [this]

theorem read_apply (P : PolyCode) (m : ℕ) : read P m = rational (readCode P m) := by
  by_cases hm : m < P.length
  · rw [read,Finsupp.finsetSum_apply,sum_eq_single_of_mem m (mem_range.mpr hm)]
    · simp
    intro i _ hi
    simp [hi]
  rw [read_outside (le_of_not_gt hm)]
  simp [readCode,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hm),natQ,rational]

theorem read_val (P : PolyCode) (m : ℕ) : val (readCode P m) = (read P m : ℝ) := by
  rw [read_apply]
  simp [rational,Scalar.Numeric.val]

theorem read_surjective : Function.Surjective read := by
  intro p
  obtain ⟨N,hN⟩ := exists_nat_subset_range p.support
  let P : PolyCode := List.ofFn fun m : Fin N => pack (p m)
  refine ⟨P,?_⟩
  ext m
  by_cases hm : m < N
  · rw [read_apply]
    simp [P,readCode,List.getD_eq_getElem?_getD,hm,unpack_pack]
  have hh : P.length ≤ m := by simpa [P] using le_of_not_gt hm
  exact (read_outside hh).trans (Finsupp.notMem_support_iff.mp (fun h => hm
    (mem_range.mp (hN h)))).symm

theorem row_read (P : PolyCode) (j : ℕ) :
    row j (read P) = ∑ m ∈ range P.length, read P m * coeff j m := by
  simp only [read_apply]
  simp only [read,row,map_sum,Finsupp.linearCombination_single,smul_eq_mul]

theorem row_outside {P : PolyCode} {j : ℕ} (hj : P.length ≤ j) : row j (read P) = 0 := by
  rw [row_read]
  apply sum_eq_zero
  intro m hm
  simp [coeff,not_le.mpr ((mem_range.mp hm).trans_le hj)]

section Arithmetic

variable {α : Type} [Primcodable α]

private theorem exact_read {P : α → PolyCode} {m : α → ℕ} (hp : Primrec P) (hm : Primrec m) :
    Exact (fun x => (read (P x) (m x) : ℂ)) :=
  ⟨_,read_pr.comp hp hm,fun x => by simp [readQ,read_val]⟩

private theorem exact_coeff {j m : α → ℕ} (hj : Primrec j) (hm : Primrec m) :
    Exact (fun x => (coeff (j x) (m x) : ℂ)) := by
  have hd := Primrec.nat_sub.comp hm hj
  have hr := ((Exact.nat hj).mul (((Exact.nat hj).add Exact.one).pow (.const 2)).inv).pow
    (Primrec.const 2)
  have h := Exact.branch (Primrec.nat_le.comp hj hm)
    ((hr.pow hd).mul (Exact.nat (Plane.Taylor.factorial_pr.comp hd)).inv) Exact.zero
  simpa [coeff,rate,div_eq_mul_inv,apply_ite Rat.cast] using h

private theorem exact_row {P : α → PolyCode} {j : α → ℕ} (hp : Primrec P) (hj : Primrec j) :
    Exact (fun x => (row (j x) (read (P x)) : ℂ)) := by
  simp only [row_read,Rat.cast_sum,Rat.cast_mul]
  apply Exact.sum (Primrec.list_length.comp hp)
  exact (exact_read (hp.comp .fst) .snd).mul (exact_coeff (hj.comp .fst) .snd)

private theorem exact_eq {f g : α → ℚ}
    (hf : Exact (fun x => (f x : ℂ))) (hg : Exact (fun x => (g x : ℂ))) :
    PrimrecPred (fun x => f x = g x) := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  apply ((ltQ_pr.comp ha hb).not.and (ltQ_pr.comp hb ha).not).of_eq
  intro x
  rw [ltQ_iff,ltQ_iff,not_lt,not_lt,← le_antisymm_iff,eq_comm,
    ← Complex.ofReal_injective.eq_iff]
  change readQ (a x) = readQ (b x) ↔ _
  rw [ha',hb',Rat.cast_inj]

private theorem eq_zero {f : α → ℚ} (hf : Exact (fun x => (f x : ℂ))) :
    PrimrecPred (fun x => f x = 0) :=
  exact_eq (g := fun _ => 0) hf (by simpa using (Exact.zero (α := α)))

private theorem cap_read {P : α → PolyCode} {m : α → ℕ} (hp : Primrec P) (hm : Primrec m) :
    PrimrecPred (fun x => |read (P x) (m x)| ≤ cap (m x)) := by
  have hc := invQ_pr.comp (mulQ_pr.comp (Primrec.const (natQ 3))
    (natQ_pr.comp (Plane.Taylor.factorial_pr.comp hm)))
  apply (ltQ_pr.comp hc (absQ_pr.comp (read_pr.comp hp hm))).not.of_eq
  intro x
  simp only [ltQ_iff,inv_val,mul_val,nat_val,abs_val,read_val,not_lt,cap,one_div]
  rw [← Rat.cast_le (K := ℝ)]
  simp

end Arithmetic

section FiniteTests

variable {α β : Type} [Primcodable α] [Primcodable β]
variable {p q : α → Prop}

private theorem cp_pre {r : β → Prop} {f : α → β} (hr : ComputablePred r) (hf : Primrec f) :
    ComputablePred (fun x => r (f x)) :=
  ComputablePred.computable_iff_re_compl_re'.mpr ⟨pre hr.to_re hf,pre (P := fun b => ¬r b) hr.not.to_re hf⟩

private theorem cp_and (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun x => p x ∧ q x) := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨both hp.to_re hq.to_re,?_⟩
  apply (either hp.not.to_re hq.not.to_re).of_eq
  intro x
  tauto

private theorem cp_imp (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun x => p x → q x) := by
  apply (cp_and hp hq.not).not.of_eq
  intro x
  tauto

private theorem cp_all {N : α → ℕ} {r : α → ℕ → Prop} (hn : Primrec N)
    (hr : ComputablePred (fun z : α × ℕ => r z.1 z.2)) :
    ComputablePred (fun x => ∀ i < N x, r x i) := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨enum_all hn hr.to_re,?_⟩
  simp only [not_forall,exists_prop]
  apply Index.project_enumerable
  exact both (Primrec.nat_lt.comp .snd (hn.comp .fst)).computablePred.to_re hr.not.to_re

private theorem cp_le {N : α → ℕ} {r : α → ℕ → Prop} (hn : Primrec N)
    (hr : ComputablePred (fun z : α × ℕ => r z.1 z.2)) :
    ComputablePred (fun x => ∀ i ≤ N x, r x i) := by
  apply (cp_all (r := r) (Primrec.succ.comp hn) hr).of_eq
  intro x
  simp only [Nat.lt_succ_iff]

end FiniteTests

variable {A : ℕ → Set ℕ}

private theorem bounded_settled (a : Set ℕ) (k n : ℕ) (P : PolyCode) :
    Settled a cap k n (read P) ↔
      (∀ m < P.length, |read P m| ≤ cap m) ∧
      (∀ m ≤ k, read P m = 0) ∧
      (∀ j < P.length, 0 < j → j ∉ a → row j (read P) = 0) ∧
      (∀ j ≤ n, 0 < j → j ∈ a → row j (read P) ≠ 0) := by
  constructor
  · rintro ⟨hb,hk,hz,hn⟩
    exact ⟨fun m _ => hb m,hk,fun j _ => hz j,fun j hj hp => hn j hp hj⟩
  rintro ⟨hb,hk,hz,hn⟩
  refine ⟨fun m => ?_,hk,fun j hp ha => ?_,fun j hp hj => hn j hj hp⟩
  · rcases lt_or_ge m P.length with hm|hm
    · exact hb m hm
    rw [read_outside hm,abs_zero]
    exact (cap_pos m).le
  rcases lt_or_ge j P.length with hj|hj
  · exact hz j hj hp ha
  exact row_outside hj

private theorem settled_test {α : Type} [Primcodable α]
    (hA : ComputablePred (fun z : ℕ × ℕ => z.2 ∈ A z.1))
    {e k n : α → ℕ} {P : α → PolyCode}
    (he : Primrec e) (hk : Primrec k) (hn : Primrec n) (hp : Primrec P) :
    ComputablePred (fun x => Settled (A (e x)) cap (k x) (n x) (read (P x))) := by
  have hi : Primrec (fun z : α × ℕ => z.2) := .snd
  have hpos := (Primrec.nat_lt.comp (.const 0) hi).computablePred
  have hm := cp_pre hA ((he.comp .fst).pair hi)
  have hrow := (eq_zero (exact_row (hp.comp .fst) hi)).computablePred
  simp only [bounded_settled]
  refine cp_and (cp_all (Primrec.list_length.comp hp) ?_) ?_
  · exact (cap_read (hp.comp .fst) hi).computablePred
  refine cp_and (cp_le hk ?_) ?_
  · exact (eq_zero (exact_read (hp.comp .fst) hi)).computablePred
  refine cp_and (cp_all (Primrec.list_length.comp hp) ?_) (cp_le hn ?_)
  · exact cp_imp hpos (cp_imp hm.not hrow)
  exact cp_imp hpos (cp_imp hm hrow.not)

theorem settled_comp (hA : ComputablePred (fun z : ℕ × ℕ => z.2 ∈ A z.1)) :
    ComputablePred (fun z : ℕ × ℕ × ℕ × PolyCode =>
      Settled (A z.1) cap z.2.1 z.2.2.1 (read z.2.2.2)) :=
  settled_test hA .fst (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd))
    (Primrec.snd.comp (Primrec.snd.comp .snd))

private theorem preserving_test {α : Type} [Primcodable α]
    {n : α → ℕ} {P Q : α → PolyCode}
    (hn : Primrec n) (hp : Primrec P) (hq : Primrec Q) :
    ComputablePred (fun x =>
      (∀ m ≤ n x, read (Q x) m = read (P x) m) ∧
      ∀ j, 0 < j → j ≤ n x → row j (read (P x)) ≠ 0 →
        row j (read (Q x)) = row j (read (P x))) := by
  have hi : Primrec (fun z : α × ℕ => z.2) := .snd
  have hpos := (Primrec.nat_lt.comp (.const 0) hi).computablePred
  have hP := exact_row (hp.comp .fst) hi
  have hQ := exact_row (hq.comp .fst) hi
  refine cp_and (cp_le hn ?_) ?_
  · exact (exact_eq (exact_read (hq.comp .fst) hi) (exact_read (hp.comp .fst) hi)).computablePred
  have ht := cp_imp hpos (cp_imp (eq_zero hP).computablePred.not (exact_eq hQ hP).computablePred)
  apply (cp_le (r := fun x j => 0 < j → row j (read (P x)) ≠ 0 →
    row j (read (Q x)) = row j (read (P x))) hn ht).of_eq
  intro x
  exact ⟨fun h j hp hj => h j hj hp,fun h j hj hp => h j hp hj⟩

theorem admits_comp (hA : ComputablePred (fun z : ℕ × ℕ => z.2 ∈ A z.1)) :
    ComputablePred (fun z : ℕ × ℕ × ℕ × PolyCode × PolyCode =>
      Admits (A z.1) z.2.1 z.2.2.1 (read z.2.2.2.1) (read z.2.2.2.2)) := by
  have ht := Primrec.snd (α := ℕ) (β := ℕ × ℕ × PolyCode × PolyCode)
  have hn := Primrec.fst.comp (Primrec.snd.comp ht)
  have hp := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hq := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  exact cp_and (settled_test hA .fst (Primrec.fst.comp ht) (Primrec.succ.comp hn) hq)
    (preserving_test hn hp hq)

end Stability.Slit.Interpolation
