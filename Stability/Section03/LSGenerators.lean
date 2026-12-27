import Stability.Section03.LSPropagation

/-! Bounds on the actual generators used by the pulse schedule. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real

def Force (l : Letter) (z : Sample) := l.field z.1.e z.1.t z.2 z.1.x

theorem component_bound {z : Sample} (h : Zone 0 z) (k : Kind) : ‖k.field z.1.x‖ ≤ z.1.T^2 := by
  have hT : 1 ≤ z.1.T := by have := h.1; norm_num at this; linarith
  have hT' : z.1.T ≤ z.1.T^2 := by nlinarith
  have hr := h.2.2.1
  have hx := hr.trans hT'
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hs
  have h₁ := hT.trans hT'
  have hn := sq_nonneg z.1.T
  cases k <;> simp [Kind.field,Prod.norm_def,Real.norm_eq_abs,hx,hs,h₁,hn,
    (abs_cos_le_one z.1.x.2).trans h₁,(abs_sin_le_one z.1.x.2).trans h₁]

theorem generator_bound (l : Letter) :
    ∃ K : ℕ, ∀ᶠ z in regime,
      ‖Force l z‖ ≤ z.1.T^K ∧ |(Force l z).1| ≤ (z.1.T^2)⁻¹ := by
  obtain ⟨K,hK⟩ := (amp_tame l).bound
  refine ⟨K+2,?_⟩
  have hnorm : ∀ᶠ z in regime, ‖Force l z‖ ≤ z.1.T^(K+2) := by
    filter_upwards [hK,occurs 0] with z hk hz
    change ‖amp l z.1 z.2 • l.k.field z.1.x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,pow_add]
    exact mul_le_mul hk (component_bound hz _) (norm_nonneg _) (pow_nonneg z.1.pos.le _)
  apply hnorm.and
  by_cases hn : l.n = 0
  · refine Eventually.of_forall fun z => ?_
    rcases l.fixed hn with h|h|⟨h,h'⟩
    · simp [Force,Letter.field,h,Kind.field]; positivity
    · simp [Force,Letter.field,h,Kind.field]; positivity
    · have ht := z.1.pos
      simp only [Force,Letter.field,Letter.speed,h,Kind.field,Prod.smul_fst,
        smul_eq_mul,hn,pow_zero,mul_one,abs_mul,h']
      exact mul_le_of_le_one_right (by positivity : 0 ≤ (z.1.T^2)⁻¹) (abs_sin_le_one _)
  have ht : PolyBound (fun p _ => p.T^2) :=
    ⟨2,Eventually.of_forall fun z => (abs_of_nonneg (sq_nonneg z.1.T)).le⟩
  filter_upwards [amp_small l (Nat.pos_of_ne_zero hn) ht 2,occurs 0] with z hs hz
  rw [abs_mul,abs_of_nonneg (sq_nonneg z.1.T)] at hs
  have hh := mul_le_mul_of_nonneg_left (component_bound hz l.k) (abs_nonneg (amp l z.1 z.2))
  have hnorm' : ‖Force l z‖ ≤ (z.1.T^2)⁻¹ := by
    change ‖amp l z.1 z.2 • l.k.field z.1.x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact hh.trans hs.le
  exact (show |(Force l z).1| ≤ ‖Force l z‖ from le_max_left _ _).trans hnorm'

theorem list_bound (w : List Letter) :
    ∃ K : ℕ, ∀ᶠ z in regime, ∀ l ∈ w,
      ‖Force l z‖ ≤ z.1.T^K ∧ |(Force l z).1| ≤ (z.1.T^2)⁻¹ := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons l w ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨M,hM⟩ := generator_bound l
    refine ⟨max M K,?_⟩
    filter_upwards [hK,hM,large 1] with z hk hm ht
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨hm.1.trans (pow_le_pow_right₀ ht (le_max_left _ _)),hm.2⟩
    · exact ⟨(hk a h).1.trans (pow_le_pow_right₀ ht (le_max_right _ _)),(hk a h).2⟩

end Stability.Pulses.Word
