import Stability.Section03.LSAdvance
import Stability.Section03.LSCrossings
import Stability.Section03.LSInvariant

/-! # Starting a physical orbit on the zero section -/
noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ}
    (A : Coded P a D J d)

def seed (T : ℝ) : Space 2 :=
  (![√(T⁻¹),0],![√(T⁻¹),0])

theorem seed_Z {T : ℝ} (ht : 0 < T) : Z (seed T) = T⁻¹ := by
  simp [seed,Z,Real.sq_sqrt ht.le]

theorem seed_X {T : ℝ} (ht : 0 < T) : X (seed T) = T⁻¹ := seed_Z ht

def seed_chart (e : ℕ) {T : ℝ} (ht : 0 < T) : Chart where
  e := e
  t := ⟨T,ht⟩
  x := (T⁻¹,0)
  θ := 0
  pt := Coding.atPoint e (seed T)
  parameter := rfl
  time := seed_Z ht
  radius := seed_X ht
  pos := inv_pos.mpr ht
  clock_cos := by simp [Coding.atPoint,seed,Real.sq_sqrt ht.le,ht.ne',
    zSq]
  clock_sin := by simp [Coding.atPoint,seed]
  phase_cos := by simp [Coding.atPoint,seed,Real.sq_sqrt ht.le,ht.ne',
    wSq]
  phase_sin := by simp [Coding.atPoint,seed]

theorem seed_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T : ℝ in atTop, ‖seed T‖ < δ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_inv_atTop_zero.eventually
    (gt_mem_nhds (by positivity : 0 < δ^2/2))] with T ht h
  have hb := norm_sq (seed T)
  rw [seed_Z ht,seed_X ht] at hb
  nlinarith

theorem launch_step (e : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ h : A.Crossings e T, ∀ (p : ℝ → Point) S θ φ,
      Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ →
      Ici 0 ⊆ S → θ 0 = 0 → φ 0 = 0 →
      (∀ s, 0 ≤ s → p s input = (e:ℝ)) → (∀ s, 0 ≤ s → zSq (p s) = T⁻¹) →
      wSq (p 0) = T⁻¹ →
      AtSection (test P a D e T) (c^A.M) (T^A.B)⁻¹ (1/T^J) (fun t => wSq (p t)) := by
  filter_upwards [advance e (A.exponent e) A.n A.Q A.time] with T ha
  intro h p S θ φ hl hs hθ hφ he hz hx
  apply at_section h hl hs hθ hφ
  intro t ht hr
  rw [hx] at hr
  apply ha θ p he hz (fun s hs' => hl.clock s (hs hs')) t ht hr
  intro u hu hu'
  exact short h hl (hs ht) (hs (ht.trans hu)) hu hu' (by linarith [hr.2,h.large])

end Stability.Pulses.Word.Coded
