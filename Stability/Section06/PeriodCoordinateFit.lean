import Stability.Section06.PeriodPlane

/-! # Smooth quotients at the coordinate cuts

At a cut the prescribed sign makes the sum of the ordinate and its
target nonzero. Off the cut the defining factor itself is nonzero.
A sum of squares therefore produces a smooth quotient on the full
domain. The curve equation gives fourth-order contact for the
ordinate, hence the split function has the required quadratic fit. -/

noncomputable section
namespace Stability.Period.Routing
open Set
variable {ι : Type} [Fintype ι] {S : Set (Point ι)}

/-- Remove the factor `d` from `N` when `t * N = d * A` and `d` and
`t` have no common zero. -/
theorem smooth_quotient {N t d A : Point ι → ℝ}
    (hN : ∀ x ∈ S, ContDiffAt ℝ 1 N x)
    (ht : ∀ x ∈ S, ContDiffAt ℝ 1 t x)
    (hd : ∀ x ∈ S, ContDiffAt ℝ 1 d x)
    (hA : ∀ x ∈ S, ContDiffAt ℝ 1 A x)
    (hsep : ∀ x ∈ S, Sep (t x) (d x))
    (he : ∀ x ∈ S, t x * N x = d x * A x) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      ∀ x ∈ S, N x = d x * g x := by
  exact ⟨fun x => cancel (t x) (d x) (N x) (A x),
    fun x hx => both_smooth (ht x hx) (hd x hx) (hN x hx) (hA x hx) (hsep x hx),
    fun x hx => cancel_eq (hsep x hx) (he x hx)⟩

theorem ordinate_fit {u v y a b : Point ι → ℝ} {σ c : ℝ}
    (hu : ∀ x ∈ S, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ S, ContDiffAt ℝ 1 v x)
    (hy : ∀ x ∈ S, ContDiffAt ℝ 1 y x)
    (ha : ∀ x ∈ S, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x)
    (hc : ∀ x ∈ S, curve (u x) (v x) (y x) ((a x*b x)^4*c))
    (hσ : σ^2 = 1) (hz : ∀ x ∈ S, a x = 0 → y x = σ) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      ∀ x ∈ S, y x - σ = (a x)^4 * g x := by
  let A (x : Point ι) := -4 * b x ^ 4 * c * (v x + (a x * b x)^4*c * u x ^ 4)
  refine smooth_quotient (A := A) (t := fun x => y x + σ)
    (fun x hx => (hy x hx).sub contDiffAt_const)
    (fun x hx => (hy x hx).add contDiffAt_const) (fun x hx => (ha x hx).pow 4) ?_ ?_ ?_
  · intro x hx
    exact ((contDiffAt_const.mul ((hb x hx).pow 4)).mul contDiffAt_const).mul
      ((hv x hx).add (((((ha x hx).mul (hb x hx)).pow 4).mul contDiffAt_const).mul
        ((hu x hx).pow 4)))
  · intro x hx
    rw [sep_iff]
    by_cases h : a x = 0
    · left
      rw [hz x hx h]
      intro he
      have : σ = 0 := by linarith
      simp [this] at hσ
    exact Or.inr (pow_ne_zero _ h)
  intro x hx
  have h := hc x hx
  unfold curve at h
  unfold A
  linear_combination h - hσ

theorem coordinate_fits (p : Point ι → Point Output) (S : Set (Point ι)) (_hs : IsOpen S)
    (hp : ∀ x ∈ S, ContDiffAt ℝ 1 p x) (hc : ∀ x ∈ S, OnCurves (p x))
    (a b : Point ι → ℝ) (ha : ∀ x ∈ S, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x)
    (hr : ∀ x ∈ S, p x .radius₁ = a x * b x)
    (σ : ℝ) (hσ : σ^2 = 1) (hz : ∀ x ∈ S, a x = 0 → p x .ordinate₁ = σ) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      ∀ x ∈ S, Factors.split (p x) - σ * (p x .radius₂)^2 = (a x)^2 * g x := by
  have h (i : Output) (x) (hx : x ∈ S) := contDiffAt_pi.mp (hp x hx) i
  obtain ⟨g,hg,he⟩ := ordinate_fit (c := 1) (h .angle) (h .base) (h .ordinate₁) ha hb
    (fun x hx => by rw [mul_one,← hr x hx]; exact (hc x hx).1) hσ hz
  refine ⟨fun x => 2 * b x ^ 2 * p x .ordinate₂ + (p x .radius₂)^2 * a x ^ 2 * g x,?_,?_⟩
  · intro x hx
    exact ((contDiffAt_const.mul ((hb x hx).pow 2)).mul (h .ordinate₂ x hx)).add
      ((((h .radius₂ x hx).pow 2).mul ((ha x hx).pow 2)).mul (hg x hx))
  intro x hx
  rw [Factors.split,splitLeft,hr x hx]
  linear_combination (p x .radius₂)^2 * he x hx

theorem coordinate_fits₂ (p : Point ι → Point Output) (S : Set (Point ι)) (_hs : IsOpen S)
    (hp : ∀ x ∈ S, ContDiffAt ℝ 1 p x) (hc : ∀ x ∈ S, OnCurves (p x))
    (a b : Point ι → ℝ) (ha : ∀ x ∈ S, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x)
    (hr : ∀ x ∈ S, p x .radius₂ = a x * b x)
    (σ : ℝ) (hσ : σ^2 = 1) (hz : ∀ x ∈ S, a x = 0 → p x .ordinate₂ = σ) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      ∀ x ∈ S, Factors.split (p x) - σ * (2*(p x .radius₁)^2) = (a x)^2 * g x := by
  have h (i : Output) (x) (hx : x ∈ S) := contDiffAt_pi.mp (hp x hx) i
  obtain ⟨g,hg,he⟩ := ordinate_fit (c := (4:ℝ)⁻¹) (h .angle) (h .base) (h .ordinate₂) ha hb
    (fun x hx => by rw [← div_eq_mul_inv,← hr x hx]; exact (hc x hx).2) hσ hz
  refine ⟨fun x => 2 * (p x .radius₁)^2 * a x ^ 2 * g x + b x ^ 2 * p x .ordinate₁,?_,?_⟩
  · intro x hx
    exact (((contDiffAt_const.mul ((h .radius₁ x hx).pow 2)).mul ((ha x hx).pow 2)).mul
      (hg x hx)).add (((hb x hx).pow 2).mul (h .ordinate₁ x hx))
  intro x hx
  rw [Factors.split,splitLeft,hr x hx]
  linear_combination 2*(p x .radius₁)^2 * he x hx

end Stability.Period.Routing

