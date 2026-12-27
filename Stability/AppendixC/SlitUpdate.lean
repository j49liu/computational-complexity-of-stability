import Stability.AppendixC.SlitInterpolation

/-! # Finite stage updates for the rational interpolation search -/
namespace Stability.Slit.Interpolation
open Filter Topology Finset

def Admits (A : Set ℕ) (k n : ℕ) (P Q : ℕ →₀ ℚ) : Prop :=
  Settled A cap k (n+1) Q ∧ (∀ m ≤ n, Q m = P m) ∧
    ∀ j, 0 < j → j ≤ n → row j P ≠ 0 → row j Q = row j P

variable {A B : Set ℕ} {k n : ℕ} {P Q : ℕ →₀ ℚ}

/-- During a stage we impose the first m rows of B one at a time.
Every correction fixes all nonzero rows through n, even the rows
that have yet to be visited at the current stage. -/
private theorem extend_one (hB : ∀ N, ∃ j ≥ N, j ∈ B) {m : ℕ} (hm : m ≤ n)
    (hQ : Settled B cap k m Q) :
    ∃ R, Settled B cap k (m+1) R ∧ (∀ i ≤ n, R i = Q i) ∧
      ∀ j, 0 < j → j ≤ n → row j Q ≠ 0 → row j R = row j Q := by
  obtain ⟨hb,hk,hz,hn⟩ := hQ
  by_cases h : m+1 ∈ B ∧ row (m+1) Q = 0
  · let I : Set ℕ := {j | 0 < j ∧ (j ≤ n+1 ∨ j ∉ B)}
    have hg : ∀ N, ∃ j ≥ N, j ∉ I := by
      intro N
      obtain ⟨j,hj,hj'⟩ := hB (N+n+2)
      exact ⟨j,by omega,by simp [I,hj']; omega⟩
    obtain ⟨M,hM⟩ := exists_nat_subset_range Q.support
    obtain ⟨D,hD,he⟩ := polynomial (I := I) (by simp [I]) hg
      (n := m+1) ⟨by omega,.inl (by omega)⟩ (M+n+k+1)
    obtain ⟨r,hr,hrb⟩ := scale cap_pos D
    let R := Q + r • D
    have hs (j) (hj : 0 < j) (hj' : j ≤ n) (hne : row j Q ≠ 0) :
        row j R = row j Q := by
      have hjI : j ∈ I := ⟨hj,.inl (by omega)⟩
      have hjm : j ≠ m+1 := by
        rintro rfl
        exact hne h.2
      simp [R,he j hjI,hjm]
    refine ⟨R,⟨?_,?_,?_,?_⟩,?_,hs⟩
    · intro i
      by_cases hi : i ∈ Q.support
      · have := mem_range.mp (hM hi)
        simpa [R,hD i (by omega)] using hb i
      simpa [R,Finsupp.notMem_support_iff.mp hi] using hrb i
    · intro i hi
      simp [R,hk i hi,hD i (by omega)]
    · intro j hj hj'
      have hjI : j ∈ I := ⟨hj,.inr hj'⟩
      have hjm : j ≠ m+1 := fun e => hj' (e.symm ▸ h.1)
      simp [R,hz j hj hj',he j hjI,hjm]
    · intro j hj hjm hjB
      by_cases hj' : j ≤ m
      · have hn' := hn j hj hj' hjB
        rwa [hs j hj (hj'.trans hm) hn']
      have hjI : j ∈ I := ⟨hj,.inl (by omega)⟩
      obtain rfl : j = m+1 := by omega
      simp [R,h.2,he _ hjI,hr.ne']
    intro i hi
    simp [R,hD i (by omega)]
  refine ⟨Q,⟨hb,hk,hz,?_⟩,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  intro j hj hjm hjB
  by_cases hj' : j ≤ m
  · exact hn j hj hj' hjB
  obtain rfl : j = m+1 := by omega
  exact fun e => h ⟨hjB,e⟩

theorem update (hA : A ⊆ B) (hB : ∀ N, ∃ j ≥ N, j ∈ B)
    (hP : Settled A cap k n P) : ∃ Q, Admits B k n P Q := by
  have hstep (m : ℕ) (hm : m ≤ n+1) :
      ∃ Q, Settled B cap k m Q ∧ (∀ i ≤ n, Q i = P i) ∧
        ∀ j, 0 < j → j ≤ n → row j P ≠ 0 → row j Q = row j P := by
    induction m with
    | zero =>
      exact ⟨P,⟨hP.1,hP.2.1,fun j hj hj' => hP.2.2.1 j hj (fun e => hj' (hA e)),
        fun j hj hj' => by omega⟩,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨Q,hQ,hcoef,hrows⟩ := ih (by omega)
      obtain ⟨R,hR,hcoef',hrows'⟩ := extend_one hB (show m ≤ n by omega) hQ
      refine ⟨R,hR,fun i hi => (hcoef' i hi).trans (hcoef i hi),fun j hj hj' hne => ?_⟩
      have e := hrows j hj hj' hne
      exact (hrows' j hj hj' (e ▸ hne)).trans e
  exact hstep (n+1) le_rfl

section Limit
variable {A : ℕ → Set ℕ} {k : ℕ} {P : ℕ → ℕ →₀ ℚ}
    (hP : ∀ n, Settled (A n) cap k n (P n))
    (ha : ∀ n, Admits (A (n+1)) k n (P n) (P (n+1)))

include ha in
theorem stable_coeff (m n : ℕ) (hm : m ≤ n) : P n m = P m m := by
  induction n,hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((ha n).2.1 m hn).trans ih

include ha in
theorem stable_row {j l : ℕ} (hj : 0 < j) (hl : j ≤ l)
    (hne : row j (P l) ≠ 0) (n : ℕ) (hn : l ≤ n) :
    row j (P n) = row j (P l) := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact ((ha n).2.2 j hj (hl.trans hn) (ih ▸ hne)).trans ih

include hP ha in
theorem row_limit (j : ℕ) :
    Tendsto (fun n => (row j (P n) : ℂ)) atTop
      (𝓝 (laurent j (1/(1+j)) (fun m => (P m m : ℂ)))) := by
  let q : ℝ := 1/(1+j)
  let w (m : ℕ) := weight (strength q) m
  let f (n m : ℕ) := w m * (P n (j+m) : ℂ)
  let g (m : ℕ) := w m * (P (j+m) (j+m) : ℂ)
  have ht : Tendsto (fun n => ∑' m, f n m) atTop (𝓝 (∑' m, g m)) := by
    refine tendsto_tsum_of_dominated_convergence (exp_sum (strength q)).summable.norm ?_ ?_
    · intro m
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (j+m)] with n hn
      simp [g,f,stable_coeff ha _ _ hn]
    refine .of_forall ?_
    intro n m
    have hb : |(P n (j+m) : ℝ)| ≤ 1 := by
      exact_mod_cast ((hP n).1 (j+m)).trans (cap_le _)
    unfold f
    rw [norm_mul,Complex.norm_ratCast]
    exact mul_le_of_le_one_right (norm_nonneg _) hb
  exact ht.congr' (.of_forall (fun n => laurent_row j (P n)))

include hP ha in
theorem limit (hm : Monotone A) :
    (∀ m, |P m m| ≤ cap m) ∧ (∀ m ≤ k, P m m = 0) ∧
    ∀ j : ℕ, 0 < j → (laurent j (1/(1+j)) (fun m => (P m m : ℂ)) ≠ 0 ↔
      ∃ n, j ∈ A n) := by
  refine ⟨fun m => (hP m).1 m,fun m h => (hP m).2.1 m h,fun j hj => ?_⟩
  have ht := row_limit hP ha j
  constructor
  · intro h
    by_contra! hno
    apply h
    refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (.of_forall ?_)
    intro n
    simp [(hP n).2.2.1 j hj (hno n)]
  rintro ⟨n,hn⟩
  let l := max j n
  have hl : j ≤ l := le_max_left _ _
  have hmem : j ∈ A l := hm (le_max_right _ _) hn
  have hne := (hP l).2.2.2 j hj hl hmem
  have he : laurent j (1/(1+j)) (fun m => (P m m : ℂ)) = (row j (P l) : ℂ) := by
    refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop l] with r hr
    rw [stable_row ha hj hl hne r hr]
  rw [he,Rat.cast_ne_zero]
  exact hne

end Limit
end Stability.Slit.Interpolation
