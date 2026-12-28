import Stability.AppendixD.Arithmetic.Bounds

/-! Successive interpolation of fractional parts. Moving to the next
prescribed phase changes earlier, lower powers by a controlled amount.
There is no restriction on the target sequence. -/
noncomputable section
namespace Stability.Isolation.Arithmetic.Scale
open Filter Real Asymptotics Set
variable {s : Scale} {x y : ℕ → ℝ} {a b : ℤ}

theorem Growth.powDiff (hx : s.Growth x 1) (hy : s.Growth y 1)
    (hd : s.Growth (fun n => x n - y n) a) (p : ℕ) :
    s.Growth (fun n => x n ^ p - y n ^ p) (a + p) := by
  induction p with
  | zero =>
    simp only [pow_zero,sub_self]
    exact isBigO_zero _ _
  | succ p ih =>
    have hp : s.Growth (fun n => x n ^ p * (x n - y n)) (a + ↑(p+1:ℕ)) :=
      ((hx.pow p).mul hd).enlarge (by push_cast; omega)
    have hq := (ih.mul hy).enlarge (by push_cast; omega : a+↑p+1 ≤ a+↑(p+1:ℕ))
    apply (hp.add hq).congr
    intro n
    simp only [pow_succ]
    ring

private theorem step {v : ℝ} (hv : 1 ≤ v) (p : ℕ) (target : ℝ) :
    ∃ t : ℝ, v ≤ t ∧ t - v ≤ 1 / v^p ∧ ∃ k : ℤ, t^(p+1) = target + k := by
  have hv' : 0 < v := by linarith
  let w := v + 1/v^p
  have hw : v ≤ w := le_add_of_nonneg_right (by positivity)
  have hd : v^(p+1) + 1 ≤ w^(p+1) := by
    calc
      _ = v^p * w := by unfold w; rw [pow_succ]; field_simp
      _ ≤ w^p * w := by gcongr
      _ = _ := (pow_succ w p).symm
  obtain ⟨k,⟨hk₁,hk₂⟩,-⟩ :=
    existsUnique_add_zsmul_mem_Ico (show (0:ℝ) < 1 by norm_num) target (v^(p+1))
  simp only [zsmul_eq_mul,mul_one] at hk₁ hk₂
  obtain ⟨t,ht,hk⟩ := intermediate_value_Icc hw
    (f := fun x : ℝ => x^(p+1)) (by fun_prop)
    (show target + k ∈ Icc (v^(p+1)) (w^(p+1)) from ⟨hk₁,hk₂.le.trans hd⟩)
  exact ⟨t,ht.1,by unfold w at ht; linarith [ht.2],k,hk⟩

private theorem move (s : Scale) {v : ℕ → ℝ} (hv : ∀ n, s.t n ≤ v n)
    {p : ℕ} (hp : 0 < p) (target : ℕ → ℝ) :
    ∃ w : ℕ → ℝ, (∀ n, v n ≤ w n) ∧ s.Growth (fun n => w n - v n) (1-↑p) ∧
      ∃ k : ℕ → ℤ, ∀ᶠ n in atTop, w n ^ p = target n + k n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have ht (n : ℕ) : ∃ w : ℝ, ∃ k : ℤ, v n ≤ w ∧ (1 ≤ s.t n →
      w - v n ≤ 1 / v n ^ p ∧ w^(p+1) = target n + k) := by
    by_cases h : 1 ≤ s.t n
    · obtain ⟨w,h₁,h₂,k,h₃⟩ := step (h.trans (hv n)) p (target n)
      exact ⟨w,k,h₁,fun _ => ⟨h₂,h₃⟩⟩
    exact ⟨v n,0,le_rfl,fun h' => (h h').elim⟩
  choose w k hw using ht
  have h₀ := s.large.eventually (eventually_ge_atTop 1)
  refine ⟨w,fun n => (hw n).1,?_,k,h₀.mono fun n hn => ((hw n).2 hn).2⟩
  apply (s.zpower (1-↑(p+1:ℕ))).leAbs
  filter_upwards [h₀] with n hn
  rw [abs_of_nonneg (sub_nonneg.mpr (hw n).1),
      show (1:ℤ)-↑(p+1:ℕ) = -(p:ℤ) by omega,zpow_neg,zpow_natCast,← one_div]
  have hpn : 0 < s.t n := by linarith
  exact ((hw n).2 hn).1.trans (by gcongr; exact hv n)

variable {ι : Type} [Fintype ι]

theorem tune (s : Scale) (rank p : ι → ℕ) (hinj : Function.Injective rank)
    (B D : ℕ) (hb : ∀ i, B + 1 ≤ p i)
    (hd : ∀ i j, rank i < rank j → p i + D + 1 ≤ p j) (target : ι → ℕ → ℝ) :
    ∃ t : ℕ → ℝ, (∀ n, s.t n ≤ t n) ∧ s.Growth (fun n => t n - s.t n) (-↑B) ∧
      ∀ i, ∃ k : ℕ → ℤ, s.Growth (fun n => t n ^ p i - k n - target i n) (-↑D) := by
  let Good (m : ℕ) := ∃ t : ℕ → ℝ, (∀ n, s.t n ≤ t n) ∧
    s.Growth (fun n => t n - s.t n) (-↑B) ∧
    ∀ i, rank i < m → ∃ k : ℕ → ℤ,
      s.Growth (fun n => t n ^ p i - k n - target i n) (-↑D)
  have inc {t : ℕ → ℝ} (h : s.Growth (fun n => t n - s.t n) (-↑B)) : s.Growth t 1 := by
    apply ((h.enlarge (by omega : -(B:ℤ) ≤ 1)).add s.unit).congr
    exact fun _ => sub_add_cancel _ _
  have good (m : ℕ) : Good m := by
    induction m with
    | zero =>
      refine ⟨s.t,fun _ => le_rfl,?_,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
      simp only [sub_self]
      exact isBigO_zero _ _
    | succ m ih =>
      obtain ⟨v,hv,hg,hprev⟩ := ih
      by_cases he : ∃ j, rank j = m
      · obtain ⟨j,rfl⟩ := he
        obtain ⟨w,hw,hwv,k,hk⟩ := s.move hv (show 0 < p j by have := hb j; omega) (target j)
        have hwg : s.Growth (fun n => w n - s.t n) (-↑B) := by
          apply ((hwv.enlarge (show 1-(p j:ℤ) ≤ -↑B by have := hb j; omega)).add hg).congr
          intro n
          ring
        refine ⟨w,fun n => (hv n).trans (hw n),hwg,fun i hi => ?_⟩
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq | lt
        · obtain rfl := hinj eq
          refine ⟨k,Growth.eventuallyEq (X := fun _ => 0) (isBigO_zero _ _) ?_⟩
          filter_upwards [hk] with n hn
          rw [hn]
          ring
        obtain ⟨l,hl⟩ := hprev i lt
        have step := (inc hwg).powDiff (inc hg) hwv (p i)
        have bd : 1 - (p j : ℤ) + p i ≤ -(D:ℤ) := by have := hd i j lt; omega
        refine ⟨l,((step.enlarge bd).add hl).congr ?_⟩
        intro n
        ring
      · refine ⟨v,hv,hg,fun i hi => hprev i ?_⟩
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => he ⟨i,h⟩)
  obtain ⟨t,h,hg,ht⟩ := good ((Finset.univ.sup rank)+1)
  exact ⟨t,h,hg,fun i => ht i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩

end Stability.Isolation.Arithmetic.Scale
