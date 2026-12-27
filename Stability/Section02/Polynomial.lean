import Plane.CubeTaylorUpper

/-! Sparse polynomial lists and exact Taylor names in dimension n + 2. -/
noncomputable section
namespace Stability.Poly
open Plane Pad Power Euler Scalar Numeric Rates

abbrev Table (n : ℕ) := List (Multi n × VectorCode n)

variable {n : ℕ}

def decode (n e : ℕ) : Table n :=
  (@Encodable.decode (Table n) Primcodable.toEncodable e).getD []

def encode (l : Table n) : ℕ := @Encodable.encode (Table n) Primcodable.toEncodable l

@[simp] theorem decode_encode (l : Table n) : decode n (encode l) = l := by
  rw [decode,encode,@Encodable.encodek (Table n) Primcodable.toEncodable]
  rfl

theorem decode_pr (n : ℕ) : Primrec (decode n) := Primrec.option_getD.comp .decode (.const _)
theorem encode_pr (n : ℕ) : Primrec (encode (n := n)) := .encode

def zeroVec (n : ℕ) : VectorCode n :=
  (Encodable.encode (natQ 0,natQ 0),fun _ => natQ 0)

def plus (a b : VectorCode n) : VectorCode n :=
  (Encodable.encode (addQ (Net.unpack a.1).1 (Net.unpack b.1).1,
    addQ (Net.unpack a.1).2 (Net.unpack b.1).2),fun i => addQ (a.2 i) (b.2 i))

theorem plus_pr (n : ℕ) : Primrec₂ (plus (n := n)) := by
  have ha := Net.unpack_pr.comp (Primrec.fst.comp (Primrec.fst
    (α := VectorCode n) (β := VectorCode n)))
  have hb := Net.unpack_pr.comp (Primrec.fst.comp (Primrec.snd
    (α := VectorCode n) (β := VectorCode n)))
  exact ((Primrec.encode.comp ((addQ_pr.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
    (addQ_pr.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb)))).pair
    (tuple_pr fun i => addQ_pr.comp (Primrec.fin_app.comp (Primrec.snd.comp .fst) (.const i))
      (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const i)))).to₂

@[simp] theorem read_zero : Power.read (zeroVec n) = 0 := by
  ext i
  · fin_cases i <;> simp [Power.read,zeroVec,-Encodable.encode_prod_val]
  · simp [Power.read,zeroVec,-Encodable.encode_prod_val]

@[simp] theorem read_plus (a b : VectorCode n) : Power.read (plus a b) = Power.read a + Power.read b := by
  ext i
  · fin_cases i <;> simp [Power.read,plus,-Encodable.encode_prod_val]
  · simp [Power.read,plus,-Encodable.encode_prod_val]

/-- Multiple occurrences of the same multi-index contribute additively. -/
def coeff (l : Table n) (k : Multi n) :=
  l.foldr (fun p v => if p.1 = k then plus p.2 v else v) (zeroVec n)

theorem coeff_pr (n : ℕ) : Primrec₂ (coeff (n := n)) := by
  change Primrec (fun z : Table n × Multi n => coeff z.1 z.2)
  refine Primrec.list_foldr (h := fun (z : Table n × Multi n) (p : (Multi n × VectorCode n) × VectorCode n) => if p.1.1 = z.2 then plus p.1.2 p.2 else p.2)
    .fst (.const (zeroVec n)) ?_
  exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
    (Primrec.snd.comp .fst)) ((plus_pr n).comp (Primrec.snd.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)) (Primrec.snd.comp .snd)).to₂

def bound (l : Table n) := l.foldr (fun p m => max (degree p.1 + 1) m) 0

theorem bound_pr (n : ℕ) : Primrec (bound (n := n)) :=
  Primrec.list_foldr (h := fun _ (p : (Multi n × VectorCode n) × ℕ) => max (degree p.1.1 + 1) p.2) .id (.const 0)
    (Primrec.nat_max.comp (Primrec.succ.comp ((degree_pr n).comp
      (Primrec.fst.comp (Primrec.fst.comp .snd)))) (Primrec.snd.comp .snd)).to₂

def eval (l : Table n) (x : Space n) :=
  (l.map fun p => monomial x p.1 • Power.read p.2).sum

theorem represents (l : Table n) (x : Space n) :
    HasSum (fun k => monomial x k • Power.read (coeff l k)) (eval l x) := by
  induction l with
  | nil => simp [coeff,eval]
  | cons a l ih =>
    have ht := (hasSum_ite_eq a.1 (monomial x a.1 • Power.read a.2)).add ih
    simp only [eval,List.map_cons,List.sum_cons]
    apply ht.congr_fun
    intro k
    by_cases h : a.1 = k
    · simp [coeff,h,smul_add]
    · simp [coeff,h,Ne.symm h]

theorem beyond (l : Table n) (k : Multi n) (hk : bound l ≤ degree k) :
    Power.read (coeff l k) = 0 := by
  induction l with
  | nil => simp [coeff]
  | cons a l ih =>
    change max (degree a.1 + 1) (bound l) ≤ degree k at hk
    have h : a.1 ≠ k := fun e => by have := (max_le_iff.mp hk).1; rw [e] at this; omega
    simpa [coeff,h] using ih (max_le_iff.mp hk).2

def program (n : ℕ) : Program n where
  coeff e k v := coeff (decode n e) k = v
  cutoff e _ _ N := bound (decode n e) = N
  coeff_re := (Primrec.eq.comp ((coeff_pr n).comp ((decode_pr n).comp .fst)
    (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).computablePred.to_re
  cutoff_re := (Primrec.eq.comp ((bound_pr n).comp ((decode_pr n).comp .fst))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

theorem name (n e : ℕ) : ExactName (program n) e
    (fun k => Power.read (coeff (decode n e) k)) (eval (decode n e)) := by
  refine ⟨represents _,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N hN s hs
  rw [Finset.sum_eq_zero (fun k hk => by dsimp only; rw [beyond _ k (le_trans (le_of_eq hN) (hs k hk)),
    norm_zero,mul_zero])]
  positivity

def field (n e : ℕ) := eval (decode n e)

/-- The top degree is measured after all cancellations. -/
def ExactDegree (d : ℕ) (l : Table n) :=
  (∀ k, d < degree k → Power.read (coeff l k) = 0) ∧
    ∃ k, degree k = d ∧ Power.read (coeff l k) ≠ 0

def Domain (n d e : ℕ) := field n e 0 = 0 ∧ ExactDegree d (decode n e)

theorem upper (n d : ℕ) :
    Upper PiThree (Domain n d) (fun e => ODE.LS (field n e)) ∧
    Upper SigmaThree (Domain n d) (fun e => ODE.LAS (field n e)) ∧
    Upper PiTwo (Domain n d) (fun e => ODE.GAS (field n e)) :=
  Power.upper (p := program n) (fun e _ => ⟨_,name n e⟩) (fun _ h => h.1)

theorem compile (n : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, field n e 0 = 0 →
    Accepts (f e) (field n e) := by
  obtain ⟨f,hf,h⟩ := Power.index (program n)
  exact ⟨f,hf,fun e hz => ⟨hz,_,h _ _ _ (name n e)⟩⟩

end Stability.Poly
