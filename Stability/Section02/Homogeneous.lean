import Plane.CubeTaylorUpper

/-!
# Homogeneous Lyapunov stability

For a homogeneous field it suffices to search for a ball whose trajectories
never go strictly outside the unit ball. Bounded continuation supplies global
solutions on that ball. A dilation and a positive time change then give LS.
-/
namespace Stability

open Plane Plane.Euler Scalar Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {d : ℕ}

/-- Homogeneity in the sense of Section 2. The zero field may satisfy the
identity for more than one degree. -/
def Homogeneous (d : ℕ) (F : E → E) : Prop :=
  ∀ (c : ℝ) (x : E), F (c • x) = c ^ d • F x

/-- Writing the time factor as a quotient also covers degree zero. -/
theorem Homogeneous.dilate (h : Homogeneous d F) {x : E} {γ : ℝ → E}
    (hγ : ODE.Solves F x γ) {c : ℝ} (hc : 0 < c) :
    ODE.Solves F (c • x) (fun t => c • γ (c ^ d / c * t)) := by
  refine ⟨by simp [hγ.1], fun t ht => ?_⟩
  let a := c ^ d / c
  have ha : 0 < a := by unfold a; positivity
  have hm : MapsTo (fun s => a * s) (Ici 0) (Ici 0) :=
    fun _ hs => mul_nonneg ha.le hs
  have hd : HasDerivWithinAt (fun s => a * s) a (Ici 0) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s := Ici 0)
  have hh := ((hγ.2 _ (hm ht)).scomp t hd hm).const_smul c
  rw [smul_smul, show c * a = c ^ d by unfold a; field_simp, ← h c] at hh
  exact hh

theorem Homogeneous.ls_iff (h : Homogeneous d F) {f : Evolution E}
    (hr : ODE.Realizes f F) :
    ODE.LS F ↔ ∃ k : ℕ, ¬f.Violates (1 / (k + 1)) 1 := by
  constructor
  · intro hs
    simpa using (f.ls_iff.mp (hr.ls.mpr hs)) 0
  rintro ⟨k,hk⟩ ε he
  let c := ε / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c * (1 / (k + 1)), by positivity, fun x hx => ?_⟩
  let y := c⁻¹ • x
  have hy : ‖y‖ < 1 / (k + 1) := by
    rw [show y = c⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ hc).mpr hx
  have hb (s : ℝ) (hs : 0 ≤ s) (hl : f.live y s) : ‖f.run y s‖ ≤ 1 :=
    le_of_not_gt (fun hg => hk ⟨y,hy,s,hs,hl,hg⟩)
  have hl := f.continuation y 1 hb
  let γ := fun t => c • f.run y (c ^ d / c * t)
  have hγ : ODE.Solves F x γ := by
    simpa only [y, smul_inv_smul₀ hc.ne'] using h.dilate (hr.solve y hl) hc
  refine ⟨⟨γ,hγ⟩, fun η hη t ht => ?_⟩
  rw [← (hr.maximal _ _ hη _ ht).2, (hr.maximal _ _ hγ _ ht).2]
  have ht' : 0 ≤ c ^ d / c * t := by positivity
  calc
    ‖γ t‖ = c * ‖f.run y (c ^ d / c * t)‖ := by
      unfold γ
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hb _ ht' (hl _ ht')) hc.le
    _ < ε := by unfold c; linarith

variable [FiniteDimensional ℝ E] [CompleteSpace E] {g : Grid E} {p : Routines}

/-- A single Σ⁰₂ test on codes of Euler routines. Validity, the equilibrium
condition and homogeneity are promises. -/
theorem homogeneous_ls_upper {D : ℕ → Prop} {X : ℕ → E → E}
    (hF : ∀ e, D e → LocallyLipschitz (X e)) (hz : ∀ e, D e → X e 0 = 0)
    (hv : ∀ e, D e → Valid g p e (X e))
    (hh : ∀ e, D e → Homogeneous d (X e)) :
    Upper SigmaTwo D (fun e => ODE.LS (X e)) := by
  have hen : Enumerable (fun e k => Exit g p e 0 k) :=
    Partrec.comp (exit_re g p) ((Computable.fst.pair (.const 0)).pair .snd)
  refine ⟨_, ⟨_, hen, fun _ => Iff.rfl⟩, fun e he => ?_⟩
  obtain ⟨f,ht,hr⟩ := model (hF e he) (hz e he)
  simp only [(hh e he).ls_iff hr, exit_spec ht (hv e he), Nat.cast_zero, zero_add, div_one]

open Plane.Pad.Power

/-- The Σ⁰₂ upper bound for exact Taylor programs, in dimension n+2. -/
theorem homogeneous_taylor_upper {n : ℕ} {p : Pad.Power.Program n}
    {D : ℕ → Prop} {X : ℕ → Space n → Space n}
    (h : ∀ e, D e → ∃ A, ExactName p e A (X e)) (hz : ∀ e, D e → X e 0 = 0)
    (hh : ∀ e, D e → Homogeneous d (X e)) :
    Upper SigmaTwo D (fun e => ODE.LS (X e)) := by
  obtain ⟨r,hr⟩ := Pad.Power.routines p
  apply homogeneous_ls_upper (g := Pad.Power.grid n) (p := r) _ hz _ hh
  · intro e he
    obtain ⟨_,hA⟩ := h e he
    exact hA.locallyLipschitz
  · intro e he
    obtain ⟨A,hA⟩ := h e he
    exact hr e A (X e) hA

end Stability
