import Stability.AppendixC.SlitBasis

/-! # Disjoint supports and exact stabilization

For an unbounded set of desired nonzero rows, settle one row at each
stage. Each correction starts strictly beyond all degrees used so far.
An arbitrary positive rational majorant on the individual coefficients
can therefore be imposed at every stage. -/
noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset Classical

variable {δ : ℕ → ℚ} {A : Set ℕ}

theorem scale (hδ : ∀ m, 0 < δ m) (B : ℕ →₀ ℚ) :
    ∃ r : ℚ, 0 < r ∧ ∀ m, |r * B m| ≤ δ m := by
  let f (m : ℕ) := δ m / (1 + |B m|)
  have hp (m) : 0 < f m := div_pos (hδ m) (by positivity)
  obtain ⟨i,_,hi⟩ := exists_min_image (insert 0 B.support) f (by simp)
  refine ⟨f i,hp _,fun m => ?_⟩
  by_cases hm : m ∈ B.support
  · have h := hi m (mem_insert_of_mem hm)
    rw [abs_mul,abs_of_pos (hp _)]
    have hh := (le_div_iff₀ (by positivity : (0:ℚ)<1+|B m|)).mp h
    linarith [hp i]
  · rw [Finsupp.notMem_support_iff.mp hm,mul_zero,abs_zero]
    exact (hδ m).le

def Settled (A : Set ℕ) (δ : ℕ → ℚ) (k n : ℕ) (P : ℕ →₀ ℚ) : Prop :=
  (∀ m, |P m| ≤ δ m) ∧ (∀ m ≤ k, P m = 0) ∧
  (∀ j, 0 < j → j ∉ A → row j P = 0) ∧
  (∀ j, 0 < j → j ≤ n → j ∈ A → row j P ≠ 0)

theorem advance (hA : ∀ N, ∃ j ≥ N, j ∈ A) (hδ : ∀ m, 0 < δ m)
    {k n : ℕ} {P : ℕ →₀ ℚ} (hP : Settled A δ k n P) :
    ∃ Q, Settled A δ k (n+1) Q ∧ (∀ m ≤ n, Q m = P m) ∧
      ∀ j, 0 < j → j ≤ n → row j Q = row j P := by
  obtain ⟨hb,hk,hz,hn⟩ := hP
  by_cases h : n+1 ∈ A ∧ row (n+1) P = 0
  · let I : Set ℕ := {j | 0 < j ∧ (j ≤ n+1 ∨ j ∉ A)}
    have hg : ∀ N, ∃ j ≥ N, j ∉ I := by
      intro N
      obtain ⟨j,hj,hj'⟩ := hA (N+n+2)
      exact ⟨j,by omega,by simp [I,hj']; omega⟩
    obtain ⟨M,hM⟩ := exists_nat_subset_range P.support
    obtain ⟨B,hB,he⟩ := polynomial (I := I) (by simp [I]) hg
      (n := n+1) ⟨by omega,.inl le_rfl⟩ (M+n+k+1)
    obtain ⟨r,hr,hrb⟩ := scale hδ B
    let Q := P + r • B
    have hs (j) (hj : 0 < j) (hj' : j ≤ n) : row j Q = row j P := by
      have hjI : j ∈ I := ⟨hj,.inl (by omega)⟩
      simp [Q,he j hjI,show j ≠ n+1 by omega]
    refine ⟨Q,⟨?_,?_,?_,?_⟩,?_,hs⟩
    · intro m
      by_cases hm : m ∈ P.support
      · have := mem_range.mp (hM hm)
        simpa [Q,hB m (by omega)] using hb m
      · simpa [Q,Finsupp.notMem_support_iff.mp hm] using hrb m
    · intro m hm
      simp [Q,hk m hm,hB m (by omega)]
    · intro j hj hj'
      have hjI : j ∈ I := ⟨hj,.inr hj'⟩
      have hjn : j ≠ n+1 := fun e => hj' (e.symm ▸ h.1)
      simp [Q,hz j hj hj',he j hjI,hjn]
    · intro j hj hjn hjA
      by_cases hj' : j ≤ n
      · rw [hs j hj hj']
        exact hn j hj hj' hjA
      have hjI : j ∈ I := ⟨hj,.inl hjn⟩
      obtain rfl : j = n+1 := by omega
      simp [Q,h.2,he _ hjI,hr.ne']
    · intro m hm
      simp [Q,hB m (by omega)]
  refine ⟨P,⟨hb,hk,hz,?_⟩,fun _ _ => rfl,fun _ _ _ => rfl⟩
  intro j hj hjn hjA
  by_cases hj' : j ≤ n
  · exact hn j hj hj' hjA
  obtain rfl : j = n+1 := by omega
  exact fun e => h ⟨hjA,e⟩

theorem stages (hA : ∀ N, ∃ j ≥ N, j ∈ A) (hδ : ∀ m, 0 < δ m) (k : ℕ) :
    ∃ P : ℕ → ℕ →₀ ℚ, (∀ n, Settled A δ k n (P n)) ∧
      (∀ m n, m ≤ n → P n m = P m m) ∧
      (∀ j n, 0 < j → j ≤ n → row j (P n) = row j (P j)) := by
  let S (n : ℕ) := {P : ℕ →₀ ℚ // Settled A δ k n P}
  let start : S 0 := ⟨0,fun m => by simpa using (hδ m).le,by simp,by simp,
    fun j hj hj' => by omega⟩
  let step (n : ℕ) (p : S n) : S (n+1) :=
    ⟨(advance hA hδ p.property).choose,(advance hA hδ p.property).choose_spec.1⟩
  let P (n : ℕ) := Nat.rec (motive := S) start step n
  refine ⟨fun n => (P n).val,fun n => (P n).property,?_,?_⟩
  · intro m n hm
    induction n,hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact ((advance hA hδ (P n).property).choose_spec.2.1 m hn).trans ih
  intro j n hj hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact ((advance hA hδ (P n).property).choose_spec.2.2 j hj hn).trans ih

end Stability.Slit.Interpolation

