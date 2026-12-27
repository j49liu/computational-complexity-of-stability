import Stability.Section11.AverageBoxes

/-! A formula for the value at zero and both strict Lyapunov margins.
The field table is fixed. All coefficient slots and both positive
constants will be existentially quantified. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

open QE (Row Env DNF holds outside meet atom neg opposite every)
open Filter Topology

def clause (n : ℕ) (w : Prefix) : DNF :=
  let p := candidate n w
  meet (opposite (atom (QE.sq (n+2)) 0) ++ atom p.1 0)
    (opposite (inside n) ++ meet (lower n w p.1) (lower n w (neg p.2)))

def formula (n : ℕ) (w : Prefix) : DNF :=
  meet (meet (atom (margin n) 1) (atom (radius n) 1)) (every (box n) (clause n w))

def Local (F : Space n → Space n) (m : ℕ) (a r : ℝ) (P : Space n → ℝ) (x : Space n) :=
  (x = 0 → P x = 0) ∧
    (‖x‖ < r → a * ‖x‖ ^ m ≤ P x ∧ a * ‖x‖ ^ m ≤ -slope P F x)

theorem zero_spec (n : ℕ) (τ : Env) :
    holds τ (atom (QE.sq (n+2)) 0) ↔ state n τ = 0 := by
  rw [QE.holds_atom,QE.sign_zero,QE.sq_spec,QE.zero_iff,state]
  simp

theorem clause_spec (w : Prefix) {ρ τ : Env} (ho : outside (box n) ρ τ)
    (ha : 0 < ρ (n+2)) :
    holds τ (clause n w) ↔ Local (table n w) (order w) (ρ (n+2)) (ρ (n+3))
      (expr (values n ρ) (order w)) (state n τ) := by
  obtain ⟨hv,hd⟩ := (candidate_spec ρ w n).2 τ ho
  have ea := outside_main ho (le_refl (n+2))
  have er := outside_main ho (show n+2 ≤ n+3 by omega)
  have hτ : 0 < τ (n+2) := by rwa [ea]
  unfold clause
  dsimp only
  rw [QE.holds_meet,QE.holds_union,QE.holds_opposite,zero_spec,QE.holds_atom,QE.sign_zero,
    QE.holds_union,QE.holds_opposite,inside_spec,QE.holds_meet,lower_spec n τ _ _ hτ,
    lower_spec n τ _ _ hτ,QE.read_neg,hv,hd,ea,er,Local]
  exact and_congr imp_iff_not_or.symm imp_iff_not_or.symm

theorem formula_spec (n : ℕ) (w : Prefix) (ρ : Env) :
    holds ρ (formula n w) ↔
      0 < ρ (n+2) ∧ 0 < ρ (n+3) ∧ ∀ x, Local (table n w) (order w) (ρ (n+2)) (ρ (n+3))
        (expr (values n ρ) (order w)) x := by
  simp only [formula,QE.holds_meet,margin,radius,QE.holds_atom,QE.sign_pos,QE.read_ind,
    QE.holds_every]
  constructor
  · rintro ⟨⟨ha,hr⟩,h⟩
    refine ⟨ha,hr,fun x => ?_⟩
    obtain ⟨τ,ho,rfl⟩ := set_state ρ x
    exact (clause_spec w ho ha).mp (h τ ho)
  rintro ⟨ha,hr,h⟩
  exact ⟨⟨ha,hr⟩,fun τ ho => (clause_spec w ho ha).mpr (h _)⟩

theorem feasible_iff (n : ℕ) (w : Prefix) :
    QE.feasible (formula n w) ↔ FiniteTest n w := by
  constructor
  · rintro ⟨ρ,h⟩
    obtain ⟨ha,hr,hs⟩ := (formula_spec n w ρ).mp h
    let c := values n ρ
    change Test _ (order w)
    refine ⟨form c,?_,ρ (n+2),ha,?_⟩
    · rw [partial_form]
      exact (hs 0).1 rfl
    rw [partial_form]
    filter_upwards [Metric.ball_mem_nhds (0 : Space n) hr] with x hx
    exact (hs x).2 (mem_ball_zero_iff.mp hx)
  change Test _ (order w) → _
  rintro ⟨p,hp,a,ha,hb⟩
  rw [partial_coefficients] at hp hb
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨ρ,hc,h₁,h₂⟩ := assign (coefficients p) a r
  refine ⟨ρ,(formula_spec n w ρ).mpr ?_⟩
  rw [hc,h₁,h₂]
  exact ⟨ha,hr,fun x => ⟨fun hx => by rw [hx,hp],fun hx => hs (mem_ball_zero_iff.mpr hx)⟩⟩

end Stability.Average.Words
