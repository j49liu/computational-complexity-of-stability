import Stability.AppendixC.SlitScalar
import Stability.AppendixC.SlitPadding

/-! # Compiling scalar Taylor names into a single vector program

The coordinate algorithms need only be computable. The program index
depends primitive recursively on the input even after adjoining sinks. -/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Euler Scalar Numeric

namespace VectorCompiler
variable {n : ℕ}

private theorem eq_re {α β : Type} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    REPred (fun x => f x = g x) := by
  have he : PrimrecPred (fun y : β × β => y.1 = y.2) := Primrec.eq.comp .fst .snd
  obtain ⟨d,h⟩ := he.computablePred
  exact ComputablePred.to_re ⟨fun x => d (f x,g x),h.comp (hf.pair hg)⟩

private theorem comp_tuple {α β : Type} [Primcodable α] [Primcodable β]
    {g : α → Fin n → β} (h : ∀ i, Computable (fun x => g x i)) :
    Computable g := by
  induction n with
  | zero =>
    exact (Computable.const (α := α) (fun i : Fin 0 => (Fin.elim0 i : β))).of_eq
      (fun x => Subsingleton.elim _ _)
  | succ n ih =>
    have ht : Computable (fun x => Fin.tail (g x)) := ih (fun i => h i.succ)
    have hc : Primrec (fun y : β × (Fin n → β) => (Fin.cons y.1 y.2 : Fin (n+1) → β)) :=
      Power.cons_pr .fst .snd
    exact (hc.to_comp.comp ((h 0).pair ht)).of_eq (fun x => Fin.cons_self_tail (g x))

private theorem comp_sum {g : Fin n → ℕ → ℕ} (h : ∀ i, Computable (g i)) :
    Computable (fun x => ∑ i, g i x) := by
  induction n with
  | zero => simpa using (Computable.const (α := ℕ) (0 : ℕ))
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact Primrec.nat_add.to_comp.comp (h 0) (ih (g := fun i => g i.succ) (fun i => h i.succ))

def vector (a : Fin 2 → QCode) (b : Fin n → QCode) : VectorCode n :=
  (Encodable.encode (a 0,a 1),b)

theorem read_vector (a : Fin 2 → QCode) (b : Fin n → QCode) :
    Power.read (vector a b) = (fun i => val (a i),fun i => val (b i)) :=
  Prod.ext (funext fun i => by fin_cases i <;> simp only [Power.read,vector,Fin.zero_eta,Fin.mk_one,
    Net.pt_zero,Net.pt_one,Net.unpack_encode]) rfl

private theorem scalar_norm (a : Fin n → QCode) :
    ‖fun i => val (a i)‖ ≤ ∑ i, |val (a i)| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |val (a j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem vector_norm (a : Fin 2 → QCode) (b : Fin n → QCode) :
    ‖Power.read (vector a b)‖ ≤ (∑ i, |val (a i)|) + (∑ i, |val (b i)|) := by
  rw [read_vector,Prod.norm_def]
  exact max_le ((scalar_norm a).trans (le_add_of_nonneg_right (by positivity)))
    ((scalar_norm b).trans (le_add_of_nonneg_left (by positivity)))

private theorem pi_sum {ι κ : Type} {f : ι → κ → ℝ} {x : κ → ℝ}
    (h : ∀ i, HasSum (fun r => f r i) (x i)) : HasSum f x := by
  rw [HasSum,tendsto_pi_nhds]
  intro i
  simpa only [HasSum, Finset.sum_apply] using h i

private theorem coeff_comp {A : ℕ → Multi n → VectorCode n} (h : Computable₂ A) :
    Computable₂ fun e => FivePad.coeff (A e) := by
  let q := fun y : Multi (n+1) × VectorCode n =>
    if y.1.2 0 = 0 then Padding.vector y.2 else if y.1 = Power.unit 0 then Padding.sink n
    else Poly.zeroVec (n+1)
  have h' : Primrec q :=
    Primrec.ite (Primrec.eq.comp (Primrec.fin_app.comp (Primrec.snd.comp .fst) (.const 0))
      (.const 0)) ((FivePad.vector_pr n).comp .snd)
      (Primrec.ite (Primrec.eq.comp .fst (.const (Power.unit 0))) (.const _) (.const _))
  have he : Computable (fun x : ℕ × Multi (n+1) => q (x.2,A x.1 (FivePad.drop x.2))) :=
    h'.to_comp.comp (Computable.snd.pair
      (h.comp .fst ((FivePad.drop_pr n).to_comp.comp .snd)))
  change Computable (fun x : ℕ × Multi (n+1) => FivePad.coeff (A x.1) x.2)
  exact he.of_eq (fun x => rfl)

/-- A vector Taylor expansion with a common computable truncation order. -/
structure Data (F : ℕ → Space n → Space n) where
  c : ℕ → Multi n → VectorCode n
  N : ℕ → ℕ → ℕ
  cp : Computable₂ c
  np : Computable₂ N
  hs : ∀ e x, HasSum (fun r => monomial x r • Power.read (c e r)) (F e x)
  ht : ∀ e R d, AbsoluteTail (fun r => Power.read (c e r)) R d (N R d)

namespace Data

variable {F : ℕ → Space n → Space n} (f : Data F)

def pad : Data (fun e => FivePad.field (F e)) where
  c e := FivePad.coeff (f.c e)
  N R d := max 2 (f.N R d)
  cp := coeff_comp f.cp
  np := Primrec.nat_max.to_comp.comp (.const 2) f.np
  hs e := FivePad.represents (f.hs e)
  ht e R d := FivePad.tail (f.ht e R d)

def program : Power.Program n where
  coeff e r v := f.c e r = v
  cutoff _ R d N := f.N R d = N
  coeff_re := eq_re (f.cp.comp .fst (Computable.fst.comp .snd)) (Computable.snd.comp .snd)
  cutoff_re := eq_re
    (f.np.comp (Computable.fst.comp .snd) (Computable.fst.comp (Computable.snd.comp .snd)))
    (Computable.snd.comp (Computable.snd.comp .snd))

theorem name (e : ℕ) :
    ExactName f.program e (fun r => Power.read (f.c e r)) (F e) := by
  refine ⟨f.hs e,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N h
  exact h ▸ f.ht e R d

include f in
theorem compile (hz : ∀ e, F e 0 = 0) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Accepts (g e) (F e) := by
  obtain ⟨g,hg,h⟩ := Power.index f.program
  exact ⟨g,hg,fun e => ⟨hz e,_,h _ _ _ (f.name e)⟩⟩

include f in
theorem padded (m : ℕ) : Nonempty (Data (fun e => extend (F e) m)) := by
  induction m with
  | zero => exact ⟨f⟩
  | succ m ih =>
    obtain ⟨d⟩ := ih
    exact ⟨d.pad⟩

end Data

private theorem tail {c : Multi n → VectorCode n} {M : ℕ → ℕ}
    (h : ∀ (R : ℕ) (s : Finset (Multi n)),
      ∑ r ∈ s, (R:ℝ)^degree r * ‖Power.read (c r)‖ ≤ M R) (R d : ℕ) :
    AbsoluteTail (fun r => Power.read (c r)) R d (M (2*R)+d) := by
  intro s hs
  let L := M (2*R)
  have hL : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^L)
  rw [mul_one]
  refine le_trans ?_ ((h (2*R) s).trans hL)
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  calc
    _ = (2:ℝ)^(L+d) * ((R:ℝ)^degree r * ‖Power.read (c r)‖) := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^degree r * ((R:ℝ)^degree r * ‖Power.read (c r)‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hs r hr)) (by positivity)
    _ = _ := by push_cast; rw [mul_pow,mul_assoc]

private theorem mass {m : ℕ} {a : Fin m → ℕ → Multi n → QCode} {M : Fin m → ℕ → ℕ}
    (hm : ∀ i e (R : ℕ) (s : Finset (Multi n)),
      ∑ r ∈ s, (R:ℝ)^degree r * |val (a i e r)| ≤ M i R)
    (e R : ℕ) (s : Finset (Multi n)) :
    ∑ r ∈ s, (R:ℝ)^degree r * (∑ i, |val (a i e r)|) ≤ ∑ i, (M i R : ℝ) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ => hm i e R s)

theorem collect {F : ℕ → Space n → Space n}
    (h₁ : ∀ i, Named (fun e x => (F e x).1 i))
    (h₂ : ∀ i, Named (fun e x => (F e x).2 i)) : Nonempty (Data F) := by
  unfold Named at h₁ h₂
  choose a M ha hM hs hm using h₁
  choose b N hb hN ht hn using h₂
  let c := fun e r => vector (fun i => a i e r) (fun i => b i e r)
  let L := fun R => (∑ i, M i R) + (∑ i, N i R)
  have hc : Computable₂ c := by
    change Computable (fun y : ℕ × Multi n => c y.1 y.2)
    have hb' : Computable (fun y : ℕ × Multi n => fun i => b i y.1 y.2) :=
      comp_tuple (fun i => (hb i).comp .fst .snd)
    exact (Primrec.encode.to_comp.comp
      (((ha 0).comp .fst .snd).pair ((ha 1).comp .fst .snd))).pair hb'
  have hL : Computable L := Primrec.nat_add.to_comp.comp (comp_sum hM) (comp_sum hN)
  refine ⟨⟨c,fun R d => L (2*R)+d,hc,
    Primrec.nat_add.to_comp.comp (hL.comp (Primrec.nat_mul.to_comp.comp (.const 2) .fst)) .snd,
    ?_,?_⟩⟩
  · intro e x
    have h₁' : HasSum (fun r => (monomial x r • Power.read (c e r)).1) (F e x).1 := by
      apply pi_sum
      intro i
      simpa only [c,read_vector,Prod.smul_fst,Pi.smul_apply,smul_eq_mul] using hs i e x
    have h₂' : HasSum (fun r => (monomial x r • Power.read (c e r)).2) (F e x).2 := by
      apply pi_sum
      intro i
      simpa only [c,read_vector,Prod.smul_snd,Pi.smul_apply,smul_eq_mul] using ht i e x
    exact h₁'.prodMk h₂'
  · intro e
    apply tail (M := L)
    intro R s
    simp only [L,Nat.cast_add,Nat.cast_sum]
    refine le_trans ?_ (add_le_add (mass hm e R s) (mass hn e R s))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (vector_norm _ _) (by positivity)

end VectorCompiler

/-- Uniform compilation of scalar names in any dimension, with any fixed
number of additional contracting coordinates. -/
theorem named_compile {n : ℕ} {F : ℕ → Space n → Space n} (hz : ∀ e, F e 0 = 0)
    (h₁ : ∀ i, Named (fun e x => (F e x).1 i))
    (h₂ : ∀ i, Named (fun e x => (F e x).2 i)) (m : ℕ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Accepts (g e) (extend (F e) m) := by
  obtain ⟨f⟩ := VectorCompiler.collect h₁ h₂
  obtain ⟨d⟩ := f.padded m
  exact d.compile (fun e => extend_zero (hz e) m)

end Stability.Slit
