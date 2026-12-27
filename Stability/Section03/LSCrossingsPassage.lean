import Stability.Section03.LSCrossingsPartition
import Stability.Section03.LSFlowLift
import Stability.Section03.LSInvariantSmall

/-! # The passage clause for the actual polynomial lists

The clock parameter is the reciprocal of the conserved squared radius.
A passage from a sufficiently small input rules out both stationary
planes. Hence the lifted trajectory is defined on the full live interval. -/
noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ}
  (A : Coded P a D J d) (e : ℕ)

theorem strip_lift :
    ∀ᶠ T : ℝ in atTop, ∀ (h : A.Crossings e T) (x : Space 2),
      (Z x)⁻¹ = T → 0 < X x →
        ∃ θ φ, Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩
          (fun u => Coding.atPoint e ((A.flow e).run x u)) {u | (A.flow e).live x u} θ φ := by
  filter_upwards [boost_ring (A.exponent e) e] with T hb
  intro h x hz hx
  have he : Z x = T⁻¹ := by rw [← hz,inv_inv]
  have hp : 0 < Z x := he.symm ▸ inv_pos.mpr h.pos
  obtain ⟨y,hy,_⟩ := covers (Coding.atPoint e x) e rfl hp hx
  obtain ⟨θ,φ,_,_,hl⟩ := A.lifted e h.pos he hx hb y hy
  exact ⟨θ,φ,hl⟩

theorem passage (η : ℝ) (hη : η ∈ Ioo (0:ℝ) (1/4)) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → ∀ s u : ℝ, 0 ≤ s → s ≤ u → (A.flow e).live x u →
      MapsTo (X ∘ (A.flow e).run x) (Icc s u) (Icc η (2*η)) →
      ∃ T C μ : ℝ, B ≤ T ∧ 1 ≤ C ∧ 0 < μ ∧
        Along (test P a D e T) C μ η (X ((A.flow e).run x s)) (X ((A.flow e).run x u)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((eventually_ge_atTop B).and
    ((A.crossings e).and ((drift_small A.n (div_pos hη.1 (by norm_num : (0:ℝ) < 4))).and
      (A.strip_lift e))))
  obtain ⟨δ,hδ,hsmall⟩ := small hη.1 L
  refine ⟨δ,hδ,?_⟩
  intro x hx s u hs hsu hu hr
  obtain ⟨hx',_,hz⟩ := hsmall x hx
  obtain ⟨hp,hq⟩ := A.positive_of_passage (e := e) (t := s) hx'
    (hr (left_mem_Icc.mpr hsu)).1
  obtain ⟨hB,h,hd,hl⟩ := hL _ (hz hp)
  obtain ⟨θ,φ,hl⟩ := hl h x rfl hq
  have hi : Icc s u ⊆ {v | (A.flow e).live x v} :=
    fun _ hv => Evolution.live_mono hu ⟨hs.trans hv.1,hv.2⟩
  exact ⟨_,_,_,hB,A.scale,h.step.1,along h hl hi hsu hη hr hd⟩

/-- The same argument supplies the large-clock clause of BoundedData.
An initial point on the response plane cannot visit this strip. -/
theorem turns (R : ℝ) (hR : 2 ≤ R) :
    ∀ᶠ W : ℝ in atTop, ∀ x : Space 2, (Z x)⁻¹ = W →
      ∀ s u, 0 ≤ s → s ≤ u → (A.flow e).live x u →
        MapsTo (X ∘ (A.flow e).run x) (Icc s u) (Icc R (R+1)) →
        ∃ θ C μ, 1 ≤ C ∧ 0 < μ ∧ TurnControl (test P a D e W)
          (X ∘ (A.flow e).run x) θ s u C μ (1/4) := by
  filter_upwards [eventually_ge_atTop (R+3),A.crossings e,A.strip_lift e,
    drift_small A.n (by norm_num : (0:ℝ) < 1/4)] with W hW h hl hd
  intro x hz s u hs hsu hu hr
  have hq : 0 < X x := by
    apply (X_nonneg x).lt_of_ne
    intro he
    have h₀ : R ≤ X ((A.flow e).run x s) := (hr (left_mem_Icc.mpr hsu)).1
    rw [A.fixed (Or.inr he.symm)] at h₀
    linarith
  obtain ⟨θ,φ,hl⟩ := hl h x hz hq
  have hi : Icc s u ⊆ {v | (A.flow e).live x v} :=
    fun _ hv => Evolution.live_mono hu ⟨hs.trans hv.1,hv.2⟩
  exact high_control h hl hi hr hW hd

end Stability.Pulses.Word.Coded
