import Stability.Section08.TensorLinear

/-! # A common tensor order for finitely many odd polynomials -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

open MvPolynomial

theorem parity (p : MvPolynomial (Option (Fin n)) ℚ) :
    ∃ m : ℕ, ∀ k ≥ m, Represents k
      (fun e x => (run e x p + (-1:ℝ)^k * run e (-x) p) / 2) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun k _ => ?_⟩
    simpa [run] using Represents.constant (n := n) a k
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,fun k hk => ((ha k (by omega)).add (hb k (by omega))).congr ?_⟩
    intro e x _
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    rcases i with _|i
    · refine ⟨a,fun k hk => (ha k hk).parameter.congr ?_⟩
      intro e x _
      simp only [map_mul, run, aeval_X, Option.elim]
      ring
    refine ⟨a+1,fun k hk => ?_⟩
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    apply ((ha l (by omega)).letter i).congr
    intro e x _
    simp only [map_mul, run, aeval_X, Option.elim, Pi.neg_apply, pow_succ]
    ring

theorem eventual_order {F : ℕ → V (Fin n) → V ι}
    (h : ∀ i, RatForm (fun e x => F e x i)) (ho : ∀ e x, F e (-x) = -F e x) :
    ∃ m : ℕ, ∀ k ≥ m, Odd k → ∀ i, Represents k (fun e x => F e x i) := by
  choose p hp using h
  choose a ha using fun i => parity (p i)
  refine ⟨Finset.univ.sup a,fun k hk hk' i => ?_⟩
  have hl := (Finset.le_sup (f := a) (Finset.mem_univ i)).trans hk
  apply (ha i k hl).congr
  intro e x _
  simp only [hp,ho,Pi.neg_apply,hk'.neg_one_pow]
  ring

structure Code (k : ℕ) (F : ℕ → V (Fin n) → V ι) where
  value : ℕ → V (Word n k) → V ι
  poly : ∀ i, RatForm (fun e y => value e y i)
  scale : ∀ e (c : ℝ) y, value e (c • y) = c • value e y
  correct : ∀ e x, sq x = 1 → value e (mono x) = F e x

omit [Fintype ι] in
theorem code_exists {F : ℕ → V (Fin n) → V ι}
    (h : ∀ i, Represents k (fun e x => F e x i)) : Nonempty (Code k F) := by
  choose L hp hs he using h
  exact ⟨⟨fun e y i => L i e y,hp,fun e c y => funext fun i => hs i e c y,
    fun e x hx => funext fun i => he i e x hx⟩⟩

omit [Fintype ι] in
theorem Code.lifted {F : ℕ → V (Fin n) → V ι} (A : Code k F)
    (e : ℕ) (σ : ℝ) {u : V (Fin n)} (hu : sq u = 1) :
    A.value e (block (lift k σ u)) = (σ * half) • F e u := by
  rw [lift_block,A.scale,A.correct e u hu]

end Stability.Uniform.Tensor
