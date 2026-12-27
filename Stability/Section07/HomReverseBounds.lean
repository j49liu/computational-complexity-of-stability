import Stability.Section07.HomReverse

/-! # Annuli and amplification for the even-degree field

A bound valid at all real times transfers with its original constants.
A positive-time witness transfers in the northern half-space, where
the change of time preserves the order of the two endpoints. -/
noncomputable section
namespace Stability.Homogeneous
open Plane Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FullOrbit (F : E → E) (x : E) (γ : ℝ → E) :=
  γ 0 = x ∧ ∀ t, HasDerivAt γ (F (γ t)) t

/-- Both radii may depend on the initial condition. -/
def CompleteAnnuli (F : E → E) :=
  ∀ x, ∃ γ, FullOrbit F x γ ∧
    (x ≠ 0 → ∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ b)

/-- A single amplification constant valid on the entire time axis. -/
def TwoSidedBound (F : E → E) (C : ℝ) :=
  ∀ x, ∃ γ, FullOrbit F x γ ∧ ∀ t, ‖γ t‖ ≤ C * ‖x‖

variable {F : E → E} {w : E →L[ℝ] ℝ} {γ : ℝ → E} {x : E} {C t : ℝ}

theorem FullOrbit.solves (h : FullOrbit F x γ) : ODE.Solves F x γ :=
  ⟨h.1,fun u _ => (h.2 u).hasDerivWithinAt⟩

theorem FullOrbit.weighted (h : FullOrbit F x γ) (hf : LocallyLipschitz F)
    (hz : ∀ x, w x = 0 → F x = 0) (hb : ∀ t, ‖γ t‖ ≤ C) :
    ∃ δ, FullOrbit (fun y => w y • F y) x δ ∧ range δ = range γ ∧
      (0 < w x → ∀ t, 0 < t → ∃ s, 0 < s ∧ δ s = γ t) ∧
      (w x < 0 → ∀ t, t < 0 → ∃ s, 0 < s ∧ δ s = γ t) := by
  obtain ⟨δ,τ,h₀,hs,hm,ha,hδ,he⟩ := reverse_orbit hf hz h.2 hb
  refine ⟨δ,⟨by rw [← h₀,he,h.1],hδ⟩,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨s,rfl⟩
      obtain ⟨u,rfl⟩ := hs.2 s
      exact ⟨u,(he u).symm⟩
    rintro ⟨s,rfl⟩
    exact ⟨τ s,he s⟩
  · intro hx t ht
    exact ⟨τ t,h₀.symm.trans_lt (hm (h.1.symm ▸ hx) ht),he t⟩
  intro hx t ht
  exact ⟨τ t,h₀.symm.trans_lt (ha (h.1.symm ▸ hx) ht),he t⟩

theorem CompleteAnnuli.weighted (h : CompleteAnnuli F) (hf : LocallyLipschitz F)
    (hz : ∀ x, w x = 0 → F x = 0) : CompleteAnnuli (fun x => w x • F x) := by
  intro x
  by_cases hx : x = 0
  · subst x
    refine ⟨fun _ => 0,⟨rfl,fun t => ?_⟩,fun h => (h rfl).elim⟩
    simp only [map_zero,zero_smul]
    exact hasDerivAt_const _ _
  obtain ⟨γ,hγ,hb⟩ := h x
  obtain ⟨a,b,ha,hc⟩ := hb hx
  obtain ⟨δ,hδ,hr,_⟩ := hγ.weighted hf hz (fun t => (hc t).2)
  refine ⟨δ,hδ,fun _ => ⟨a,b,ha,fun s => ?_⟩⟩
  obtain ⟨t,ht⟩ := hr ▸ (mem_range_self (f := δ) s)
  rw [← ht]
  exact hc t

theorem TwoSidedBound.weighted (h : TwoSidedBound F C) (hf : LocallyLipschitz F)
    (hz : ∀ x, w x = 0 → F x = 0) : TwoSidedBound (fun x => w x • F x) C := by
  intro x
  obtain ⟨γ,hγ,hb⟩ := h x
  obtain ⟨δ,hδ,hr,_⟩ := hγ.weighted hf hz hb
  refine ⟨δ,hδ,fun s => ?_⟩
  obtain ⟨t,ht⟩ := hr ▸ (mem_range_self (f := δ) s)
  rw [← ht]
  exact hb t

theorem TwoSidedBound.ls (h : TwoSidedBound F C) (hf : LocallyLipschitz F) : ODE.LS F := by
  intro ε hε
  have hp : 0 < |C|+1 := by positivity
  refine ⟨ε / (|C|+1),div_pos hε hp,fun x hx => ?_⟩
  obtain ⟨γ,hγ,hb⟩ := h x
  refine ⟨⟨γ,hγ.solves⟩,fun δ hδ t ht => ?_⟩
  rw [hδ.unique hγ.solves hf (mem_Ici.mpr ht)]
  have hc : C ≤ |C| + 1 := by linarith [le_abs_self C]
  exact (hb t).trans_lt ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp hx))

theorem TwoSidedBound.weighted_ls (h : TwoSidedBound F C) (hf : LocallyLipschitz F)
    (hz : ∀ x, w x = 0 → F x = 0) : ODE.LS (fun y => w y • F y) :=
  (h.weighted hf hz).ls (weighted_lipschitz hf w)

/-- Every positive-time state of a northern orbit is reached at a
positive time by a full solution of the weighted field. -/
theorem CompleteAnnuli.northern (h : CompleteAnnuli F) (hf : LocallyLipschitz F)
    (hz : ∀ x, w x = 0 → F x = 0) (hx : 0 < w x) (hγ : ODE.Solves F x γ) (ht : 0 < t) :
    ∃ δ, FullOrbit (fun y => w y • F y) x δ ∧ ∃ s, 0 < s ∧ δ s = γ t := by
  obtain ⟨z,hz',hb⟩ := h x
  have hne : x ≠ 0 := fun he => hx.ne' (by rw [he,map_zero])
  obtain ⟨_,_,_,hc⟩ := hb hne
  obtain ⟨δ,hδ,_,hn,_⟩ := hz'.weighted hf hz (fun s => (hc s).2)
  rw [hγ.unique hz'.solves hf (mem_Ici.mpr ht.le)]
  exact ⟨δ,hδ,hn hx t ht⟩

/-- Escape from arbitrarily small northern initial data rules out
Lyapunov stability of the even-degree field. -/
theorem CompleteAnnuli.weighted_not_ls (h : CompleteAnnuli F) (hf : LocallyLipschitz F)
    (hz : ∀ x, w x = 0 → F x = 0) {ε : ℝ} (hε : 0 < ε)
    (escape : ∀ r : ℝ, 0 < r → ∃ x γ t, ‖x‖ < r ∧ 0 < w x ∧
      ODE.Solves F x γ ∧ 0 < t ∧ ε ≤ ‖γ t‖) :
    ¬ODE.LS (fun y => w y • F y) := by
  intro hs
  obtain ⟨r,hr,he⟩ := hs ε hε
  obtain ⟨x,γ,t,hx,hp,hγ,ht,hb⟩ := escape r hr
  obtain ⟨δ,hδ,s,hs',heq⟩ := h.northern hf hz hp hγ ht
  rw [← heq] at hb
  exact hb.not_gt ((he x hx).2 δ hδ.solves s hs'.le)

theorem FullOrbit.unique (h : FullOrbit F x γ) {z : ℝ → E} (hz : FullOrbit F x z)
    (hf : LocallyLipschitz F) : γ = z := by
  have rev {u : ℝ → E} (hu : FullOrbit F x u) :
      FullOrbit (-F) x (fun t => u (-t)) := by
    refine ⟨by simpa using hu.1,fun s => ?_⟩
    simpa [Function.comp_def] using! (hu.2 (-s)).scomp s (hasDerivAt_id' s).neg
  funext t
  rcases le_total 0 t with ht|ht
  · exact h.solves.unique hz.solves hf (mem_Ici.mpr ht)
  simpa using (rev h).solves.unique (rev hz).solves hf.neg
    (mem_Ici.mpr (neg_nonneg.mpr ht))

/-- The amplification bound also applies between any two points
on a full solution, in either time order. -/
theorem TwoSidedBound.compare (h : TwoSidedBound F C) (hf : LocallyLipschitz F)
    (hγ : FullOrbit F x γ) (s t : ℝ) : ‖γ t‖ ≤ C * ‖γ s‖ := by
  have shift : FullOrbit F (γ s) (fun u => γ (u+s)) := by
    refine ⟨by simp,fun u => ?_⟩
    simpa [Function.comp_def] using!
      (hγ.2 (u+s)).scomp u ((hasDerivAt_id' u).add_const s)
  obtain ⟨z,hz,he⟩ := h (γ s)
  rw [hz.unique shift hf] at he
  simpa using he (t-s)

/-- The same annulus works for every solution starting at `x`. -/
theorem CompleteAnnuli.solutions (h : CompleteAnnuli F) (hf : LocallyLipschitz F)
    (hx : x ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z, ODE.Solves F x z → ∀ t, 0 ≤ t → a ≤ ‖z t‖ ∧ ‖z t‖ ≤ b := by
  obtain ⟨u,hu,hb⟩ := h x
  obtain ⟨a,b,ha,he⟩ := hb hx
  refine ⟨a,b,ha,fun z hz t ht => ?_⟩
  rw [hz.unique hu.solves hf (mem_Ici.mpr ht)]
  exact he t

end Stability.Homogeneous
