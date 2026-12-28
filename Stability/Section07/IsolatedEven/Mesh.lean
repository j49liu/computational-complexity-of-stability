import Stability.Section07.IsolatedEven.Subdivision
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Quantitative control of barycentric subdivision -/

namespace Stability.EvenLS
noncomputable section
open Finset Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (l : List E) : E := (l.length : ℝ)⁻¹ • l.sum

theorem avg_neg (l : List E) : avg (l.map (fun x => -x)) = -avg l := by
  have hn : (l.map (fun x => -x)).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih,add_comm]
  simp [avg,hn]

def mesh (l : List E) (D : ℝ) : Prop := ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D

theorem avg_mem {l : List E} {S : Set E} (hne : 0 < l.length) (hs : Convex ℝ S)
    (hl : ∀ x ∈ l, x ∈ S) : avg l ∈ S := by
  have hp : 0 < (l.length : ℝ) := by exact_mod_cast hne
  have h : (∑ i, (l.length : ℝ)⁻¹ • l.get i) ∈ S := by
    refine hs.sum_mem (fun _ _ => (inv_pos.mpr hp).le) ?_ fun i _ => hl _ (l.get_mem i)
    simp [hp.ne']
  rw [← Finset.smul_sum,← List.sum_ofFn,List.ofFn_get] at h
  exact h

/-- A vertex contributes a zero summand to its own displacement from
the average. A ball of the indicated radius therefore contains every
vertex, hence also the center of each subface. -/
theorem dist_avg {l : List E} {q D : ℝ} (hd : mesh l D) (hD : 0 ≤ D)
    (hq : (1-q)*l.length ≤ 1) {x : E} (hx : x ∈ l) : dist x (avg l) ≤ q * D := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  have hp : 0 < l.length := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hp' : 0 < (l.length : ℝ) := by exact_mod_cast hp
  have hs : x - avg l = (l.length : ℝ)⁻¹ • ∑ j, (x - l.get j) := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,← List.sum_ofFn,
      List.ofFn_get,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp'.ne']
    rfl
  rw [dist_eq_norm,hs,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp']
  apply (norm_sum_le _ _).trans
  rw [← sum_erase (a := i) univ (show ‖x - l.get i‖ = 0 by rw [hi,sub_self,norm_zero])]
  refine (sum_le_sum (g := fun _ => D) fun j _ => ?_).trans ?_
  · rw [← dist_eq_norm]
    exact hd x hx _ (l.get_mem j)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hp,Nat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_right hq hD]

theorem seed_congr {S : Set E} {l : List E} {f g : Co E} {q D : ℝ}
    (hS : Convex ℝ S) (hl : ∀ x ∈ l, x ∈ S)
    (hd : mesh l D) (hD : 0 ≤ D) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hq : (1-q)*l.length ≤ 1)
    (h : ∀ m : List E, m.length = l.length → (∀ x ∈ m, x ∈ S) →
      mesh m (q * D) → f m = g m) : subdiv avg f l = subdiv avg g l := by
  unfold subdiv
  generalize hk : l.length = k
  induction k generalizing l S f g with
  | zero =>
    apply h []
    · exact hk.symm
    · simp
    · simp [mesh]
  | succ k ih =>
    rw [seed,seed]
    apply bd_congr
    intro m hml hlen
    have hk' : m.length = k := by omega
    have sz : (1-q)*m.length ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hml.length_le)
        (sub_nonneg.mpr h1)).trans hq
    apply ih (hS.inter (convex_closedBall (avg l) (q*D)))
      (fun x hx => ⟨hl x (hml.subset hx),mem_closedBall.mpr (dist_avg hd hD hq (hml.subset hx))⟩)
      (fun x hx y hy => hd x (hml.subset hx) y (hml.subset hy)) sz _ hk'
    intro w hw hwS hwD
    apply h (avg l :: w)
    · simp [hw,hlen]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact avg_mem (by omega) hS hl
      exact (hwS x hx).1
    · intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx <;>
        rcases List.mem_cons.mp hy with rfl | hy
      · rw [dist_self]
        exact mul_nonneg h0 hD
      · rw [dist_comm]
        exact mem_closedBall.mp (hwS _ hy).2
      · exact mem_closedBall.mp (hwS _ hx).2
      exact hwD _ hx _ hy

theorem refine_congr {S : Set E} {l : List E} {f g : Co E} {q D : ℝ} (n : ℕ)
    (hS : Convex ℝ S) (hl : ∀ x ∈ l, x ∈ S)
    (hd : mesh l D) (hD : 0 ≤ D) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hq : (1-q)*l.length ≤ 1)
    (h : ∀ m : List E, (∀ x ∈ m, x ∈ S) → mesh m (q^n * D) → f m = g m) :
    refineCo avg n f l = refineCo avg n g l := by
  induction n generalizing l D with
  | zero => exact h _ hl (by simpa using hd)
  | succ n ih =>
    apply seed_congr hS hl hd hD h0 h1 hq
    intro m hm hmS hmD
    exact ih hmS hmD (mul_nonneg h0 hD) (by rwa [hm])
      (fun p hp hpD => h p hp (by rwa [pow_succ,mul_assoc]))

end
end Stability.EvenLS
