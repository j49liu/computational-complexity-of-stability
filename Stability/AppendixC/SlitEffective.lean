import Stability.AppendixC.SlitAlgorithm
import Stability.AppendixC.SlitDecide
import Stability.AppendixC.SlitTail

/-! Lemma C.2. The algorithm returns a rational code at each
degree. The absolute tail estimate is independent of all input indices. -/
noncomputable section
namespace Stability.Slit.Interpolation
open Scalar.Numeric
open scoped ComplexConjugate

structure Output (i : Query) (c : ℕ → QCode) (a : ℕ → ℚ) (F : ℂ → ℂ) : Prop where
  coeff : ∀ m, val (c m) = (a m : ℝ)
  cap_bound : ∀ m, |a m| ≤ cap m
  jet : ∀ m ≤ i.2.2, a m = 0
  entire : AnalyticOnNhd ℂ F Set.univ
  unit : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1
  series : ∀ z, HasSum (fun m => (a m : ℂ) * z^m) (F z)
  tail_bound : ∀ R M : ℕ, (∑' m, ‖(a (m+M) : ℂ)‖ * (R:ℝ)^(m+M)) ≤ 3^(2*R) / 2^M
  zeros : ∀ j : ℕ, 0 < j → (laurent j (label j) (fun m => (a m : ℂ)) = 0 ↔
    ∃ b : ℕ, 0 < b ∧ j = 2*b ∧ ¬Shift i.1 i.2.1 b)
  pattern : Pattern F (Rates.Universal.U i.2.1) i.1

theorem Output.reflection {i c a F} (h : Output i c a F) (z : ℂ) :
    F (conj z) = conj (F z) := by
  apply (h.series _).unique
  simpa [Complex.star_def] using (h.series z).star


theorem effective : ∃ c : Query → ℕ → QCode, Computable₂ c ∧
    ∀ i, ∃ a F, Output i (c i) a F := by
  obtain ⟨P,hP,hs⟩ := algorithm read read_surjective
    (settled_comp packed_comp) (admits_comp packed_comp)
  refine ⟨fun i m => readCode (P i m) m,(read_comp.comp
    ((hP.comp .fst .snd).pair .snd)).to₂,fun i => ?_⟩
  let a := fun m => read (P i m) m
  obtain ⟨ha,hk,he⟩ := hs i
  obtain ⟨F,hF,hb,hs,hn⟩ := realize (a := a) ha
  refine ⟨a,F,fun m => read_val _ _,ha,hk,hF,hb,hs,tail ha,he,pattern_of_shift ?_⟩
  exact fun j hj => (jump_zero_iff hj hF.continuous (fun z hz => hb z hz.le)
    hn (fun z _ => hs z)).trans (he j hj)

def cutoff (R d : ℕ) := 4*R+d

theorem cutoff_pr : Primrec₂ cutoff :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .fst) .snd).to₂

theorem Output.tail {i c a F} (h : Output i c a F) (R d : ℕ) :
    (∑' m, ‖(a (m+cutoff R d) : ℂ)‖ * (R:ℝ)^(m+cutoff R d)) ≤ 1/(d+1) := by
  apply (h.tail_bound _ _).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,cutoff,pow_add,pow_mul,pow_mul]
  apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) _ (by positivity)
    (by positivity)
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) d]

end Stability.Slit.Interpolation
