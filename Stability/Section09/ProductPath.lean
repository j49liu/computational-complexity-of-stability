import Stability.Section09.ProductFlow

/-! # Selecting a label and excluding returns on a typical product orbit -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Rates.Universal Tests.Data
namespace Setup
variable {N H : ℕ} (C : Setup N H)

structure Path (e : ℕ) (v : ℝ → State N H) : Prop where
  unit : ∀ t, OnProduct (v t)
  deriv : ∀ t, HasDerivAt v (C.Z e (C.β e) (v t)) t

namespace Path
variable {C : Setup N H} {e : ℕ} {v : ℝ → State N H} (h : C.Path e v)
include h

theorem cont : Continuous v := continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt

theorem constant (t : ℝ) :
    first (v t) = first (v 0) ∧ second (v t) = second (v 0) :=
  frozen (C := C) (e := e) (b := C.β e) (w := fun _ => 1)
    (fun t => by rw [one_smul]; exact h.deriv t) t

theorem tracks : PairPath (fun t => piece (v t) .y) (fun t => piece (v t) .u)
    (C.P e ∘ v) (C.G (C.β e) ∘ v) :=
  ⟨fun t => h.unit t .y,fun t => h.unit t .u,
    fun t => pieces_deriv.mp (h.deriv t) .y,fun t => pieces_deriv.mp (h.deriv t) .u,
    (C.p_cont e).comp h.cont,(C.g_cont _).comp h.cont⟩

theorem regular (hq : 0 < label (v 0)) (hr : -1 < C.R (v 0)) :
    C.D.Regular e C.m (first (v 0)) (second (v 0))
      (gain C.M C.K C.L e (second (v 0))) (fun t => piece (v t) .y) (fun t => piece (v t) .u)
      (C.P e ∘ v) (C.G (C.β e) ∘ v) := by
  have ha : 0 < first (v 0) := pos_of_mul_pos_left hq (sq_nonneg _)
  have hb : 0 < second (v 0) := pos_of_mul_pos_right hq (sq_nonneg _)
  refine ⟨h.tracks,ha,(sq_le_size _ _).trans_eq (h.unit 0 .a),hb,gain_pos C.lower _ _ _ hb,
    h.tracks.interior C.pos hr,fun t => ?_,fun t => ?_⟩
  · rw [Function.comp_apply,P,(h.constant t).1,C.D.front_eq _ _ ha]
  · rw [Function.comp_apply,G,(h.constant t).1,(h.constant t).2]
    rfl

theorem positive (hq : 0 < label (v 0)) (hr : -1 < C.R (v 0)) : 0 < C.W (v 0) :=
  (h.regular hq hr).fast 0

theorem select (hq : 0 < label (v 0)) (hr : -1 < C.R (v 0)) (hv : Returns v)
    (ht : Typical (C.W ∘ v) (C.G (C.β e) ∘ v)) :
    (∃ j, ¬ U e j ∧ label (v 0) = scale j) ∧ ∀ T : ℝ, 0 < T → v T ≠ v 0 := by
  have he : C.W ∘ v = speed (first (v 0)) C.m ∘ (fun t => piece (v t) .y) := by
    funext t
    rw [Function.comp_apply,W,(h.constant t).1]
    rfl
  rw [he] at ht
  have hh := (h.regular hq hr).recover C.spec C.ready.1
    (hv.map (piece_cont (A := Part N H) .y)) (hv.map (piece_cont (A := Part N H) .u)) ht
  exact ⟨hh.1,fun t hp he => hh.2 t hp (congrArg (fun x => piece x .y) he)⟩

end Path

end Setup
end Stability.Reward
