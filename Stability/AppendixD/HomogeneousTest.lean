import Stability.AppendixD.HomogeneousLimit

/-! # The finiteness equivalence for homogeneous passage data

A slow passage uses only the lower estimate along launches with the
phase in the middle of a growing arc. The upper estimate and convergence
apply to all initial phases.
-/
noncomputable section
namespace Stability.Isolation.Passage
open Plane Real Filter Topology MeasureTheory Stability.Isolation.Geometry

structure HomData (m : Model) (B : ℝ → ℝ) : Prop where
  interior : ∃ δ, 0 ≤ δ ∧ ∀ x, 0 < s m.c x → s m.c x < m.c →
    ∃ γ, ODE.Solves m.field x γ ∧ Trace γ (factor B (s m.c x)) δ
  launches : ∀ᶠ w in atTop, ∀ R : ℝ, 0 < R →
    ∃ (x : State) (γ : ℝ → State) (p y t : ℕ → ℝ) (h : ℝ),
      X x = R ∧ ODE.Solves m.field x γ ∧ cos (p 0) = 0 ∧ y 0 = log R ∧
      (∀ i, 0 ≤ t i ∧ 0 < X (γ (t i)) ∧ y i = log (X (γ (t i)))) ∧
      (∀ i, HomTurn h (factor B w⁻¹) (p i) (p (i+1)) (y i) (y (i+1))) ∧
      (∀ i, -h*cos (2*p i) - h/4 ≤ y (i+1) - y i)

variable {m : Model} {B : ℝ → ℝ}

theorem HomData.unstable (r : HomData m B) (hi : ∃ C : ℝ, 0 < C ∧
    ∃ᶠ w in atTop, B w ≤ C/w^2) : ¬ ODE.LS m.field := by
  intro hs
  obtain ⟨δ,hδ,hd⟩ := hs (1/2) (by norm_num)
  let R := min (1/2) (δ^2/2)
  have hR : 0 < R := by unfold R; positivity
  have hR' : R < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let L := -log R
  have hL : 0 < L := neg_pos.mpr (log_neg hR hR')
  obtain ⟨C,hC,hg⟩ := hi
  obtain ⟨w,hw,hw₁,hw₂,hw₃,ha⟩ := (hg.and_eventually
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop C).and
      ((eventually_ge_atTop (32*L)).and r.launches)))).exists
  have hf : factor B w⁻¹ ≤ 2/w := by
    rw [factor,inv_inv]
    apply (add_le_add_right hw _).trans
    field_simp
    linarith
  have hsmall : 16*L*factor B w⁻¹ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 16*L)).trans ?_
    field_simp
    linarith
  obtain ⟨x,γ,p,y,t,h,hx,hγ,hp,hy,ht,hT,hl⟩ := ha R hR
  have hx' : ‖x‖ < δ := by
    nlinarith [norm_sq x,show R ≤ δ^2/2 from min_le_right _ _]
  obtain ⟨i,hi⟩ := hom_excursion (p := p) (y := y) hp hsmall hT hl
  obtain ⟨ht',hp',hy'⟩ := ht i
  have hlt := (hd x hx').2 γ hγ _ ht'
  have h₁ : X (γ (t i)) < 1 := by nlinarith [X_le (γ (t i)),norm_nonneg (γ (t i))]
  unfold L at hi
  linarith [log_neg hp' h₁]

theorem homogeneous {B G : ℕ → ℝ → ℝ} (h : Arithmetic.Tests B G) (e : ℕ)
    (r : m.Regular) (hf : LocallyLipschitz m.field) (d : HomData m (B e)) :
    BoundedSolutions m.field ∧ (∀ᵐ x : State, ODE.Basin m.field x) ∧
      (ODE.LS m.field ↔ Index.FiniteSection e) := by
  obtain ⟨δ,hδ,h₀⟩ := d.interior
  have hi (x : State) (ha : 0 < s m.c x) (hb : s m.c x < m.c) :
      ODE.Basin m.field x := by
    obtain ⟨γ,hγ,ht⟩ := h₀ x ha hb
    exact ⟨γ,hγ,ht.limit⟩
  obtain ⟨hb,ha⟩ := Model.long_time_of_interior r hf hi
  refine ⟨hb,ha,⟨fun hs => by_contra fun he => d.unstable (h.infinite e he) hs,fun he => ?_⟩⟩
  obtain ⟨L,hL,hb'⟩ := floor_bound (h.nonneg e) (h.finite e he)
  refine Model.ls_of_gain r hf hb (K := exp (2*δ + 1024/L))
    (Real.one_le_exp_iff.mpr (by positivity)) ?_
  intro x ha hb γ hγ t ht
  obtain ⟨η,hη,hr⟩ := h₀ x ha hb
  rw [hγ.unique hη hf (show t ∈ Set.Ici (0:ℝ) from ht)]
  simpa only [hη.1] using hr.gain hL (hb' _ ha) ht

end Stability.Isolation.Passage
