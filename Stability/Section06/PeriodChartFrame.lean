import Stability.Section06.PeriodChartFlow

/-! # Orientation of the smooth transport rows on a tube or a vertex

In a transverse section the prefix transport does not vary. Its
linear part has determinant one. We order the transverse coordinates
as right then left, so the code matrix in these coordinates has
positive determinant. The empty prefix covers the vertex boxes. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Filter Topology

theorem frame_det (l α β : Form) (v w z : U) (hw : l w = 0) (hz : l z = 0) :
    Matrix.det ![row l,row α,row β] * Matrix.det ![v,w,z] =
      l v * (α w * β z - α z * β w) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![row l,row α,row β]
  let B : Matrix (Fin 3) (Fin 3) ℝ := ![v,w,z]
  change A.det * B.det = _
  have e : A * B.transpose =
      !![l v,l w,l z; α v,α w,α z; β v,β w,β z] := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [row_apply,dotProduct,A,B]
  rw [← Matrix.det_transpose B,← Matrix.det_mul,e,Matrix.det_fin_three]
  simp [hw,hz]
  ring

theorem transverse {p : U → Z} {X Y : U → ℝ} {x v : U} {γ : ℝ → U}
    (hp : DifferentiableAt ℝ p x) (hx : DifferentiableAt ℝ X x)
    (hy : DifferentiableAt ℝ Y x) (he : γ 0 = x) (hd : HasDerivAt γ v 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), p (γ t) = p x) {u w : ℝ}
    (h₁ : HasDerivAt (X ∘ γ) u 0) (h₂ : HasDerivAt (Y ∘ γ) w 0) :
    omega₁ (state p X Y x) v = u ∧ omega₂ (state p X Y x) v = w := by
  subst x
  have hh : HasDerivAt (p ∘ γ) 0 0 :=
    (hasDerivAt_const _ (p (γ 0))).congr_of_eventuallyEq hf
  have eqp := (hp.hasFDerivAt.comp_hasDerivAt 0 hd).unique hh
  have eqx := (hx.hasFDerivAt.comp_hasDerivAt 0 hd).unique h₁
  have eqy := (hy.hasFDerivAt.comp_hasDerivAt 0 hd).unique h₂
  simp [omega₁_apply,omega₂_apply,state,jet,eqp,eqx,eqy,
    law,Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,force,force₂,Extension.first,Extension.second,
    Extension.H,Extension.beta]

variable (a : Actions) (B : Arrow)

theorem variation (l r u v : ℝ) :
    let b := 2 * Real.sqrt 2 * a.p * (u + v)
    let c := a.p * a.c * (u - v)
    let f := fun t : ℝ => B.act (a.code (l + u*t) (r + v*t))
    HasDerivAt (fun t => (f t).1) (B.a*b + B.b*c) 0 ∧
      HasDerivAt (fun t => (f t).2) (B.c*b + B.d*c) 0 := by
  have h₁ := ((hasDerivAt_id' (0:ℝ)).const_mul u).const_add l
  have h₂ := ((hasDerivAt_id' (0:ℝ)).const_mul v).const_add r
  have h₃ := ((h₁.fun_add h₂).const_mul (2*Real.sqrt 2*a.p)).const_add a.P
  have h₄ := (h₁.fun_sub h₂).const_mul (a.p*a.c)
  simpa only [Arrow.act,Actions.code,mul_one,zero_add] using And.intro
    (((h₃.const_mul B.a).const_add B.p).fun_add (h₄.const_mul B.b))
    (((h₃.const_mul B.c).const_add B.q).fun_add (h₄.const_mul B.d))


def Slice (p : U → Z) (X Y : U → ℝ) (x v : U)
    (L : List (ℝ → Law)) (l r u w : ℝ) : Prop :=
  ∃ γ : ℝ → U, γ 0 = x ∧ HasDerivAt γ v 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), p (γ t) = p x ∧
      Law.Piecewise L (a.code (l + u*t) (r + w*t)) (X (γ t),Y (γ t))

def Frame (p : U → Z) (X Y : U → ℝ) (x : U) (ω : Form) : Prop :=
  ∃ (v w z : U) (L : List (ℝ → Law)) (l r : ℝ),
    0 < Matrix.det ![v,w,z] ∧ 0 < ω v ∧ ω w = 0 ∧ ω z = 0 ∧
    (∀ T ∈ L, Law.Regular T) ∧
    Slice a p X Y x w L l r 0 1 ∧ Slice a p X Y x z L l r 1 0

variable {a B} {p : U → Z} {X Y : U → ℝ} {x : U} {ω : Form}
    {L : List (ℝ → Law)}

theorem Slice.value {l r u v : ℝ} {w : U} (h : Slice a p X Y x w L l r u v)
    (hp : DifferentiableAt ℝ p x) (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x)
    (ha : ∀ m n, Law.Piecewise L m n ↔ n = B.act m) :
    let b := 2 * Real.sqrt 2 * a.p * (u + v)
    let c := a.p * a.c * (u - v)
    omega₁ (state p X Y x) w = B.a*b + B.b*c ∧ omega₂ (state p X Y x) w = B.c*b + B.d*c := by
  obtain ⟨γ,he,hd,hf⟩ := h
  have hh := hf.mono fun _ h => (ha _ _).mp h.2
  exact transverse hp hx hy he hd (hf.mono fun _ h => h.1)
    ((variation a B l r u v).1.congr_of_eventuallyEq (hh.mono fun _ h => congrArg Prod.fst h))
    ((variation a B l r u v).2.congr_of_eventuallyEq (hh.mono fun _ h => congrArg Prod.snd h))

theorem Frame.oriented (h : Frame a p X Y x ω) (hp : DifferentiableAt ℝ p x)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x) :
    0 < determinant (state p X Y x) ω := by
  obtain ⟨v,w,z,L,l,r,hd,hv,hw,hz,hr,hs,ht⟩ := h
  obtain ⟨B,_,ha⟩ := Law.piecewise_affine hr
  obtain ⟨h₁,h₂⟩ := hs.value hp hx hy ha
  obtain ⟨h₃,h₄⟩ := ht.value hp hx hy ha
  apply pos_of_mul_pos_left _ hd.le
  unfold determinant
  rw [frame_det _ _ _ _ _ _ hw hz,h₁,h₂,h₃,h₄]
  apply mul_pos hv
  have hpos : 0 < 4 * Real.sqrt 2 * a.p ^ 2 * a.c := by
    have := a.hp
    have := a.hc
    positivity
  apply hpos.trans_eq
  linear_combination -(4 * Real.sqrt 2 * a.p ^ 2 * a.c) * B.det

end Stability.Period.Routing.Chart
