import Plane.Orbit

/-! # Changing the sign of the clock with a frozen coordinate

Each nonzero slice is a positive rescaling of the flow of either
the field or its negative. Rescaling solutions in both directions
preserves the universal quantifier over forward solutions. -/

noncomputable section
namespace Stability.Uniform
open Plane Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

namespace Flip

def frozen (r : ℕ) (f : E → E) (p : E × ℝ) : E × ℝ := (p.2 ^ r • f p.1, 0)

def field (f : E → E) (p : E × ℝ) : E × ℝ := (p.2 • f p.1, 0)

theorem frozen_one (f : E → E) : frozen 1 f = field f := by
  funext p
  simp [frozen, field]

variable {x : E} {c ε : ℝ}

def Safe (f : E → E) (x : E) (ε : ℝ) :=
  (∃ γ, ODE.Solves f x γ) ∧ ∀ γ, ODE.Solves f x γ → ∀ t, 0 ≤ t → ‖γ t‖ < ε

private theorem rescale {γ : ℝ → E} (h : ODE.Solves f x γ) (hc : 0 < c) :
    ODE.Solves (fun y => c • f y) x (fun t => γ (c * t)) := by
  refine ⟨by simp [h.1], fun t ht => ?_⟩
  have hm : MapsTo (fun s => c * s) (Ici 0) (Ici 0) :=
    fun _ hs => mul_nonneg hc.le hs
  have hd : HasDerivWithinAt (fun s => c * s) c (Ici 0) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt (s := Ici 0)
  exact (h.2 _ (hm ht)).scomp t hd hm

private theorem Safe.scale (h : Safe f x ε) (hc : 0 < c) :
    Safe (fun y => c • f y) x ε := by
  obtain ⟨⟨γ, hγ⟩, hb⟩ := h
  refine ⟨⟨_, rescale hγ hc⟩, fun η hη t ht => ?_⟩
  have hp := rescale hη (inv_pos.mpr hc)
  simp only [inv_smul_smul₀ hc.ne'] at hp
  simpa only [inv_mul_cancel_left₀ hc.ne'] using hb _ hp (c * t) (mul_nonneg hc.le ht)

theorem scale_iff (hc : 0 < c) :
    Safe (fun y => c • f y) x ε ↔ Safe f x ε := by
  refine ⟨fun h => ?_, fun h => h.scale hc⟩
  simpa only [inv_smul_smul₀ hc.ne'] using h.scale (inv_pos.mpr hc)

theorem zero_safe (hx : ‖x‖ < ε) : Safe (fun _ => (0 : E)) x ε := by
  have h : ODE.Solves (fun _ => (0 : E)) x (fun _ => x) :=
    ⟨rfl, fun t _ => (hasDerivAt_const t x).hasDerivWithinAt⟩
  refine ⟨⟨_, h⟩, fun η hη t ht => ?_⟩
  rw [hη.unique h (LocallyLipschitz.const _) ht]
  exact hx

theorem project_frozen {r : ℕ} {γ : ℝ → E × ℝ} (h : ODE.Solves (frozen r f) (x,c) γ) :
    ODE.Solves (fun y => c ^ r • f y) x (Prod.fst ∘ γ) ∧ ∀ t, 0 ≤ t → (γ t).2 = c := by
  have h₂ : ODE.Solves (fun _ => (0 : ℝ)) c (Prod.snd ∘ γ) :=
    ⟨congrArg Prod.snd h.1, fun t ht => hasFDerivAt_snd.comp_hasDerivWithinAt t (h.2 t ht)⟩
  have he (t : ℝ) (ht : 0 ≤ t) : (γ t).2 = c :=
    h₂.unique (η := fun _ => c) ⟨rfl, fun s _ => (hasDerivAt_const s c).hasDerivWithinAt⟩
      (LocallyLipschitz.const _) ht
  refine ⟨⟨congrArg Prod.fst h.1, fun t ht => ?_⟩, he⟩
  have hd := hasFDerivAt_fst.comp_hasDerivWithinAt t (h.2 t ht)
  change HasDerivWithinAt (Prod.fst ∘ γ) ((γ t).2 ^ r • f (γ t).1) (Ici 0) t at hd
  rw [he t ht] at hd
  exact hd

theorem lift_frozen {r : ℕ} {γ : ℝ → E} (h : ODE.Solves (fun y => c ^ r • f y) x γ) :
    ODE.Solves (frozen r f) (x,c) (fun t => (γ t,c)) :=
  ⟨Prod.ext h.1 rfl, fun t ht => (h.2 t ht).prodMk (hasDerivAt_const t c).hasDerivWithinAt⟩

theorem slice_frozen {r : ℕ} :
    Safe (frozen r f) (x,c) ε ↔ Safe (fun y => c ^ r • f y) x ε ∧ ‖c‖ < ε := by
  constructor
  · rintro ⟨⟨γ, hγ⟩, hb⟩
    have h₀ := hb _ hγ 0 le_rfl
    rw [hγ.1] at h₀
    exact ⟨⟨⟨_, (project_frozen hγ).1⟩, fun η hη t ht =>
      (norm_fst_le _).trans_lt (hb _ (lift_frozen (r := r) hη) t ht)⟩, (norm_snd_le _).trans_lt h₀⟩
  rintro ⟨⟨⟨γ, hγ⟩, hb⟩, hc⟩
  refine ⟨⟨_, lift_frozen (r := r) hγ⟩, fun η hη t ht => ?_⟩
  obtain ⟨hp, he⟩ := project_frozen hη
  rw [Prod.norm_def, he t ht]
  exact max_lt (hb _ hp t ht) hc

theorem project {γ : ℝ → E × ℝ} (h : ODE.Solves (field f) (x,c) γ) :
    ODE.Solves (fun y => c • f y) x (Prod.fst ∘ γ) ∧ ∀ t, 0 ≤ t → (γ t).2 = c := by
  rw [← frozen_one] at h
  simpa only [pow_one] using project_frozen h

theorem lift {γ : ℝ → E} (h : ODE.Solves (fun y => c • f y) x γ) :
    ODE.Solves (field f) (x,c) (fun t => (γ t,c)) := by
  rw [← frozen_one]
  apply lift_frozen
  simpa only [pow_one] using h

private theorem slice : Safe (field f) (x,c) ε ↔ Safe (fun y => c • f y) x ε ∧ ‖c‖ < ε := by
  simpa only [frozen_one, pow_one] using
    slice_frozen (r := 1) (f := f) (x := x) (c := c) (ε := ε)

theorem of_frozen {r : ℕ} (h : ODE.LS (frozen r f)) : ODE.LS f := by
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hc := half_pos hδ
  have hp : ‖(x,δ/2)‖ < δ := by
    rw [Prod.norm_def, Real.norm_of_nonneg hc.le]
    exact max_lt hx (half_lt_self hδ)
  exact (scale_iff (pow_pos hc r)).mp (slice_frozen.mp (hu _ hp)).1

theorem iff_both (f : E → E) : ODE.LS (field f) ↔ ODE.LS f ∧ ODE.LS (-f) := by
  constructor
  · intro h
    refine ⟨of_frozen (r := 1) (by rwa [frozen_one]), ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hc := half_pos hδ
    have hp : ‖(x,-(δ/2))‖ < δ := by
      rw [Prod.norm_def, norm_neg, Real.norm_of_nonneg hc.le]
      exact max_lt hx (half_lt_self hδ)
    apply (scale_iff hc).mp
    simpa only [Pi.neg_apply, smul_neg, neg_smul] using (slice.mp (hu _ hp)).1
  rintro ⟨h₁,h₂⟩ ε hε
  obtain ⟨δ₁, hδ₁, hp⟩ := h₁ ε hε
  obtain ⟨δ₂, hδ₂, hn⟩ := h₂ ε hε
  refine ⟨min ε (min δ₁ δ₂), lt_min hε (lt_min hδ₁ hδ₂), ?_⟩
  rintro ⟨x,c⟩ hx
  rw [Prod.norm_def, max_lt_iff] at hx
  obtain ⟨hx', hx₁, hx₂⟩ := (show ‖x‖ < ε ∧ ‖x‖ < δ₁ ∧ ‖x‖ < δ₂ by
    simpa only [lt_min_iff] using hx.1)
  refine slice.mpr ⟨?_, (lt_min_iff.mp hx.2).1⟩
  rcases lt_trichotomy 0 c with hc | hc | hc
  · exact (scale_iff hc).mpr (hp _ hx₁)
  · subst c
    simpa only [zero_smul] using zero_safe hx'
  simpa only [Pi.neg_apply, neg_smul_neg] using
    (scale_iff (f := -f) (neg_pos.mpr hc)).mpr (hn _ hx₂)

end Flip

theorem flip_iff (_hf : LocallyLipschitz f) (_hzero : f 0 = 0) :
    ODE.LS (fun p : E × ℝ => (p.2 • f p.1, (0 : ℝ))) ↔ ODE.LS f ∧ ODE.LS (-f) :=
  Flip.iff_both f

end Stability.Uniform
