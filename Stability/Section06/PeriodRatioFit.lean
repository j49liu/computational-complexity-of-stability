import Stability.Section06.PeriodPlane

/-! # Smooth divisibility at the ratio cuts

The split identity gives a second formula for the quotient of q − ar
by a² − 2. Its multiplier is nonzero at every cut. Combining the two
formulas by cancellation gives a single smooth quotient throughout S. -/
noncomputable section
namespace Stability.Period.Routing

variable {ι : Type} [Fintype ι]

private theorem ratio_identity {r q y z u v a b : ℝ}
    (hy : curve u v y (r^4)) (hz : curve u v z (q^4/4))
    (hs : splitLeft r q y z = (a^2-2)*b) :
    let w := (q^2+2*r^2)*(1+r^4*q^4*u^4)
    ((q+a*r)*w)*(q-a*r) = (a^2-2)*(-(b*splitRight r q y z) - r^2*w) := by
  have h := split_identity hy hz
  rw [hs,splitProduct] at h
  dsimp only
  linear_combination h

private theorem ratio_separated {r q a u : ℝ} (h : a^2-2 = 0 → q = a*r ∧ r ≠ 0) :
    Sep ((q+a*r)*((q^2+2*r^2)*(1+r^4*q^4*u^4))) (a^2-2) := by
  rw [sep_iff]
  by_cases ha : a^2-2 = 0
  · obtain ⟨rfl,hr⟩ := h ha
    have ha' : a ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
    left
    rw [← two_mul]
    positivity
  exact .inr ha

theorem ratio_fit (p : Point ι → Point Output) (S : Set (Point ι)) (_hs : IsOpen S)
    (hp : ∀ x ∈ S, ContDiffAt ℝ 1 p x) (hc : ∀ x ∈ S, OnCurves (p x))
    (a b : Point ι → ℝ) (ha : ∀ x ∈ S, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x)
    (hr : ∀ x ∈ S, Factors.split (p x) = ((a x)^2-2)*b x)
    (hz : ∀ x ∈ S, (a x)^2-2 = 0 →
      p x .radius₂ = a x * p x .radius₁ ∧ p x .radius₁ ≠ 0) :
    ∃ g : Point ι → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 g x) ∧
      ∀ x ∈ S, p x .radius₂ - a x * p x .radius₁ = ((a x)^2-2) * g x := by
  let r := fun x => p x .radius₁
  let q := fun x => p x .radius₂
  let w := fun x => ((q x)^2+2*(r x)^2)*(1+(r x)^4*(q x)^4*(p x .angle)^4)
  let t := fun x => (q x + a x * r x) * w x
  let d := fun x => (a x)^2 - 2
  let N := fun x => q x - a x * r x
  let A := fun x => -(b x * splitRight (r x) (q x) (p x .ordinate₁) (p x .ordinate₂))
    - (r x)^2*w x
  have hsep (x) (hx : x ∈ S) : Sep (t x) (d x) := ratio_separated (hz x hx)
  refine ⟨fun x => cancel (t x) (d x) (N x) (A x),?_,?_⟩
  · intro x hx
    have h := contDiffAt_pi.mp (hp x hx)
    have h₁ : ContDiffAt ℝ 1 r x := h .radius₁
    have h₂ : ContDiffAt ℝ 1 q x := h .radius₂
    have h₃ := h .angle
    have h₄ := h .ordinate₁
    have h₅ := h .ordinate₂
    have ha' := ha x hx
    have hb' := hb x hx
    have hw : ContDiffAt ℝ 1 w x := by unfold w; fun_prop
    have ht : ContDiffAt ℝ 1 t x := (h₂.add (ha'.mul h₁)).mul hw
    have hd : ContDiffAt ℝ 1 d x := (ha'.pow 2).sub contDiffAt_const
    have hN : ContDiffAt ℝ 1 N x := h₂.sub (ha'.mul h₁)
    have hA : ContDiffAt ℝ 1 A x := by unfold A splitRight; fun_prop
    exact both_smooth ht hd hN hA (hsep x hx)
  intro x hx
  exact cancel_eq (hsep x hx) (ratio_identity (hc x hx).1 (hc x hx).2 (hr x hx))

end Stability.Period.Routing
