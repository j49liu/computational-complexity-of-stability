import Stability.Section05.PeriodShift
import Stability.Section05.PeriodOvalsExist

/-! # Return on the two negative branches

At the actual reference point both radii are allowed to be positive.
The center of the dilation is the horizontal shift obtained by
integrating the two radial paths. -/
noncomputable section
namespace Stability.Period.Branch
open Set Real Extension Law

def Ydot (c t r : ℝ) :=
  (-2*K c r*dV t-8*(K c r)^2*U t^3*dU t)/height c t r

def X₁ (c r t : ℝ) :=
  first r (K c r) (height c t r) (U t) (V t) 0 (Ydot c t r) (dU t) (dV t)

def X₂ (c r t : ℝ) :=
  second r (K c r) (height c t r) (U t) (V t) 0 (Ydot c t r) (dU t) (dV t)

def law (r q t : ℝ) : Law :=
  {baseLaw t with p := X₁ 1 r t + X₁ 4 q t, q := X₂ 1 r t + X₂ 4 q t}

def center (r q : ℝ) := P₁ 1 r 0 + P₁ 4 q 0

variable {c r q : ℝ}

theorem Small.lift (hs : Small c r) (t : ℝ) :
    curve (U t) (V t) (height c t r) (K c r) ∧ height c t r < 0 ∧
    HasDerivAt (fun s => height c s r) (Ydot c t r) t ∧
    X₁ c r t = B₁ c t r ∧ X₂ c r t = B₂ c t r := by
  have hp := hs.safe t (right_mem_Icc.mpr hs.radius)
  have hc := Y_curve hp
  refine ⟨hc,neg_neg_of_pos (Real.sqrt_pos.mpr hp),?_,as_extension (u := U t)
    (v := V t) (du := dU t) (dv := dV t) (denominator t) rfl rfl hc (Y_ne hp) r⟩
  have hd := (((V_deriv t).const_mul (4*K c r)).const_sub 1).sub
    (((U_deriv t).pow 4).const_mul (4*(K c r)^2))
  convert! (hd.sqrt hp.ne').neg using 1
  simp only [Ydot,height,Y,disc,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  ring

def A₁ (r q t : ℝ) := P₁ 1 r t + P₁ 4 q t
def A₂ (r q t : ℝ) := P₂ 1 r t + P₂ 4 q t

theorem particular (hr : Small 1 r) (hq : Small 4 q) :
    Solves (law r q) (A₁ r q) (A₂ r q) := by
  intro t _
  obtain ⟨ha,hb⟩ := hr.primitive t
  obtain ⟨hc,hd⟩ := hq.primitive t
  obtain ⟨he,hf⟩ := (hr.lift t).2.2.2
  obtain ⟨hg,hh⟩ := (hq.lift t).2.2.2
  constructor
  · convert! ha.add hc using 1
    simp only [row₁,lin₁,law,A₁,A₂,he,hg]
    ring
  convert! hb.add hd using 1
  simp only [row₂,lin₂,law,A₁,A₂,hf,hh]
  ring

theorem solution (hr : Small 1 r) (hq : Small 4 q)
    {x y w z : ℝ → ℝ} (h : RealLoop x y w z) (a b : ℝ) :
    Solves (law r q) (fun t => A₁ r q t + (x t*a+w t*b))
      (fun t => A₂ r q t + (y t*a+z t*b)) := by
  intro t ht
  obtain ⟨ha,hb⟩ := particular hr hq t ht
  obtain ⟨hx,hy⟩ := h.left t ht
  obtain ⟨hw,hz⟩ := h.right t ht
  constructor
  · convert! ha.add ((hx.mul_const a).add (hw.mul_const b)) using 1
    simp only [row₁,lin₁,law]
    ring
  convert! hb.add ((hy.mul_const a).add (hz.mul_const b)) using 1
  simp only [row₂,lin₂,law]
  ring

theorem law_bound (r q : ℝ) : Law.Bounded (law r q) := by
  obtain ⟨M,hM,hm⟩ := base_bound
  exact ⟨M,hM,hm⟩

theorem transport (hr : Small 1 r) (hq : Small 4 q)
    {x y w z : ℝ → ℝ} (h : RealLoop x y w z) (p d : ℝ × ℝ) :
    Carries (law r q) p d ↔
      d = (center r q+x 1*(p.1-center r q)+w 1*p.2,y 1*(p.1-center r q)+z 1*p.2) := by
  let a := p.1-center r q
  let b := p.2
  let f := fun t => A₁ r q t + (x t*a+w t*b)
  let g := fun t => A₂ r q t + (y t*a+z t*b)
  have hf : Solves (law r q) f g := solution hr hq h a b
  have h₀ : (f 0,g 0) = p := by
    simp [f,g,a,b,A₁,A₂,center,h.x0,h.y0,h.w0,h.z0,(endpoints 1 r).2.1,(endpoints 4 q).2.1]
  have h₁ : (f 1,g 1) = (center r q+x 1*(p.1-center r q)+w 1*p.2,
      y 1*(p.1-center r q)+z 1*p.2) := by
    simp [f,g,a,b,A₁,A₂,center,(endpoints 1 r).1,(endpoints 4 q).1,
      (endpoints 1 r).2.2,(endpoints 4 q).2.2,add_assoc]
  rw [← h₁]
  constructor
  · rintro ⟨i,j,ha',hb',hc⟩
    have hd := Prod.mk.inj (ha'.trans h₀.symm)
    have he := (hc.difference hf).zero_end (law_bound r q)
      (sub_eq_zero.mpr hd.1) (sub_eq_zero.mpr hd.2)
    exact hb'.symm.trans (Prod.ext (sub_eq_zero.mp he.1) (sub_eq_zero.mp he.2))
  rintro rfl
  exact ⟨f,g,h₀,rfl,hf⟩

theorem exact_generators (hr : Small 1 r) (hq : Small 4 q) :
    ∃ a : Actions, a.P = center r q ∧ a.p = Oval.period ∧
      (∀ p d, Carries (law r q) p d ↔ d = a.step p .base) ∧
      (∀ l r q : ℝ, Oval.Twice 1 l r ↔ a.step (l,q) .first = (r,q)) ∧
      (∀ l r q : ℝ, Oval.Twice (√2) l r ↔ a.step (l,q) .second = (r,q)) := by
  obtain ⟨a,x,y,w,z,h,ha,hp,hb,h₁,h₂⟩ := generator_system (center r q)
  exact ⟨a,ha,hp,fun p d => by rw [hb,transport hr hq h],h₁,h₂⟩

end Stability.Period.Branch
