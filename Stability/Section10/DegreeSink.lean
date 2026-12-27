import Plane.PadStability

/-! # Preservation of the promises in Corollary 10.2 under a linear sink -/

noncomputable section
namespace Stability.DegreePad
open Plane

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

def Uniform (F : E → E) : Prop :=
  ∀ M : ℝ, ∃ B : ℝ, ∀ x, ‖x‖ ≤ M →
    (∃ v, ODE.Solves F x v) ∧ ∀ v, ODE.Solves F x v → ∀ t, 0 ≤ t → ‖v t‖ ≤ B

def Trivial (F : E → E) : Prop :=
  ∀ x v, ODE.Solves F x v → ∀ T, 0 < T → v T = x → ∀ t, 0 ≤ t → v t = 0

theorem Uniform.pad (h : Uniform F) : Uniform (Pad.field 1 F) := by
  intro M
  obtain ⟨B, hB⟩ := h M
  refine ⟨max B M, fun x hx => ?_⟩
  obtain ⟨⟨v, hv⟩, hb⟩ := hB x.1 ((norm_fst_le x).trans hx)
  refine ⟨⟨_, Pad.lift hv x.2⟩, fun u hu t ht => ?_⟩
  obtain ⟨hp, hd⟩ := Pad.project hu
  rw [Prod.norm_def, hd t ht]
  exact max_le_max (hb _ hp t ht) ((Pad.decay_small _ ht).trans ((norm_snd_le x).trans hx))

theorem Trivial.pad (h : Trivial F) : Trivial (Pad.field 1 F) := by
  intro x v hv T hT he t ht
  obtain ⟨hp, hd⟩ := Pad.project hv
  refine Prod.ext (h _ _ hp T hT (congrArg Prod.fst he) t ht) ?_
  have hz : x.2 = 0 := by
    by_contra hn
    have hlt : ‖Pad.decay x.2 T‖ < ‖x.2‖ := by
      rw [Pad.decay, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn)
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hT))
    rw [← hd T hT.le, he] at hlt
    exact (lt_irrefl _) hlt
  simp [hd t ht, hz, Pad.decay]

theorem Trivial.only_zero (h : Trivial F) (x : E) (hx : F x = 0) : x = 0 := by
  have hs : ODE.Solves F x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ?_⟩
    simpa only [hx] using (hasDerivAt_const t x).hasDerivWithinAt (s := Set.Ici 0)
  exact h _ _ hs 1 one_pos rfl 0 le_rfl

end Stability.DegreePad
