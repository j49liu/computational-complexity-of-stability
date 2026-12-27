import Stability.Section07.ChartLifts

/-! # A locally finite schedule of consecutive passages on the entire line -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport
namespace Chart
variable {K : ℝ} {F : Constants K} {P : Chart} {r : ℚ} {e i n : ℕ} {x y : ℝ} {v : ℝ → U}

theorem schedule (D : ℤ → ℝ) {b : ℝ} (hb : 0 < b) (hD : ∀ i, b ≤ D i) (a : ℝ) :
    ∃ t : ℤ → ℝ, t 0 = a ∧ (∀ i, t (i+1) = t i + D i) ∧ StrictMono t ∧
      ∀ s, ∃ i, s ∈ Ico (t i) (t (i+1)) := by
  let t := fun i : ℤ => a + (∑ j ∈ Finset.Ico (0:ℤ) i, D j) - ∑ j ∈ Finset.Ico i 0, D j
  have h₀ : t 0 = a := by simp [t]
  have step (i : ℤ) : t (i+1) = t i + D i := by
    by_cases hi : 0 ≤ i
    · have he : Finset.Ico (0:ℤ) (i+1) = insert i (Finset.Ico 0 i) := by
        ext j
        simp only [Finset.mem_Ico,Finset.mem_insert]
        omega
      simp [t,he,Finset.sum_insert,Finset.Ico_eq_empty_of_le hi,
        Finset.Ico_eq_empty_of_le (show 0 ≤ i+1 by omega)]
      ring
    have he : Finset.Ico i (0:ℤ) = insert i (Finset.Ico (i+1) 0) := by
      ext j
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    simp [t,he,Finset.sum_insert,Finset.Ico_eq_empty_of_le (show i+1 ≤ 0 by omega),
      Finset.Ico_eq_empty_of_le (show i ≤ 0 by omega)]
    ring
  have mono : StrictMono t := strictMono_int_of_lt_succ fun i => by rw [step]; linarith [hD i]
  have slope : Monotone fun i => t i - (i:ℝ)*b := by
    apply monotone_int_of_le_succ
    intro i
    rw [step]
    push_cast
    linarith [hD i]
  refine ⟨t,h₀,step,mono,fun s => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (|s-a|/b)
  have hd := (div_lt_iff₀ hb).mp hk
  have hp := slope (show (0:ℤ) ≤ k by omega)
  have hn := slope (show -(k:ℤ) ≤ 0 by omega)
  simp only [h₀] at hp hn
  push_cast at hp hn
  have hu : s < t k := by linarith [le_abs_self (s-a)]
  have hl : t (-(k:ℤ)) ≤ s := by linarith [neg_le_abs (s-a)]
  obtain ⟨i,hi,hm⟩ := Int.exists_greatest_of_bdd (P := fun z => t z ≤ s)
    ⟨k,fun z hz => (mono.lt_iff_lt.mp (hz.trans_lt hu)).le⟩ ⟨_,hl⟩
  exact ⟨i,hi,lt_of_not_ge fun h => by have := hm (i+1) h; omega⟩

end Chart
end Stability.Radial.Lift
