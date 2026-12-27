import Stability.Section05.PeriodExtension

/-! # The negative branch and the radial variation of its forcing -/
noncomputable section
namespace Stability.Period.Branch
open Real Extension

def disc (k u v : ℝ) := 1-4*k*v-4*k^2*u^4
def Y (k u v : ℝ) := -√(disc k u v)
def T₁ (r k u y h b : ℝ) := -r*(h - 4*k*u^3*b)/y
def T₂ (r k u y h b : ℝ) := k*u^3*T₁ r k u y h b + r*u^2*y*b
def S₁ (y : ℝ) := -4/y
def S₂ (k u y : ℝ) := k*u^3*S₁ y
def dS₁ (k u _v y du dv : ℝ) := 4*((-2*k*dv - 8*k^2*u^3*du)/y)/y^2
def dS₂ (k u v y du dv : ℝ) :=
  k*u^3*dS₁ k u v y du dv + 3*k*u^2*du*S₁ y

variable {r k u v y h b : ℝ}

theorem Y_curve (hp : 0 < disc k u v) : curve u v (Y k u v) k := by
  unfold curve Y
  rw [neg_sq,sq_sqrt hp.le]
  rfl

theorem Y_ne (hp : 0 < disc k u v) : Y k u v ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'

theorem velocities {du dv : ℝ} (hp : 0 < v^2+u^4)
    (ha : h = H u v du dv) (hb : b = beta u v du dv) :
    du = u*h/2 + v*b ∧ dv = v*h - 2*u^3*b := by
  rw [ha,hb,H,beta]
  constructor <;> field_simp <;> ring

theorem as_extension {du dv : ℝ} (hp : 0 < v^2+u^4)
    (ha : h = H u v du dv) (hb : b = beta u v du dv)
    (hc : curve u v y k) (hy : y ≠ 0) (r : ℝ) :
    let dy := (-2*k*dv-8*k^2*u^3*du)/y
    first r k y u v 0 dy du dv = T₁ r k u y h b ∧
    second r k y u v 0 dy du dv = T₂ r k u y h b := by
  dsimp only
  have hx := velocities hp ha hb
  have hn := A_ne hc hp
  have h₁ : first r k y u v 0 ((-2*k*dv-8*k^2*u^3*du)/y) du dv = T₁ r k u y h b := by
    unfold first T₁
    rw [← ha,hx.1,hx.2]
    field_simp
    rw [show y^2 = _ from hc]
    unfold A
    ring
  exact ⟨h₁,by rw [second,h₁,← hb,T₂]⟩

theorem in_radius {K : ℝ → ℝ} {dk : ℝ} (hk : HasDerivAt K dk r)
    (hp : 0 < disc (K r) u v) :
    HasDerivAt (fun s => Y (K s) u v)
      ((-2*dk*(v+2*K r*u^4))/Y (K r) u v) r := by
  have hd := (((hk.const_mul 4).mul_const v).const_sub 1).sub
    (((hk.pow 2).const_mul 4).mul_const (u^4))
  convert! (hd.sqrt hp.ne').neg using 1
  simp only [Y,disc,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

set_option maxHeartbeats 600000 in
theorem time {U V : ℝ → ℝ} {t du dv : ℝ} (hu : HasDerivAt U du t)
    (hv : HasDerivAt V dv t) (hp : 0 < disc k (U t) (V t)) :
    let y := fun s => Y k (U s) (V s)
    HasDerivAt (fun s => S₁ (y s)) (dS₁ k (U t) (V t) (y t) du dv) t ∧
    HasDerivAt (fun s => S₂ k (U s) (y s)) (dS₂ k (U t) (V t) (y t) du dv) t := by
  let W := fun s => Y k (U s) (V s)
  have hd := ((hv.const_mul (4*k)).const_sub 1).sub ((hu.pow 4).const_mul (4*k^2))
  have hy : HasDerivAt W ((-2*k*dv-8*k^2*U t^3*du)/W t) t := by
    convert! (hd.sqrt hp.ne').neg using 1
    simp only [W,Y,disc,Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
    ring
  have h₁ : HasDerivAt (fun s => S₁ (W s))
      (dS₁ k (U t) (V t) (W t) du dv) t := by
    convert! (hasDerivAt_const t (-4:ℝ)).div hy (Y_ne hp) using 1
    unfold dS₁
    ring
  refine ⟨h₁,?_⟩
  convert! (((hu.pow 3).const_mul k).mul h₁) using 1
  simp only [dS₂,W,Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply]
  ring


set_option maxHeartbeats 800000 in
theorem radial {K : ℝ → ℝ} {dk du dv : ℝ} (hk : HasDerivAt K dk r)
    (hkr : r*dk = 4*K r) (hp : 0 < disc (K r) u v)
    (hu : du = u*h/2 + v*b) (hv : dv = v*h - 2*u^3*b) :
    let y := fun s => Y (K s) u v
    let a := -h/4
    let c := u^2*b/4
    HasDerivAt (fun s => T₁ s (K s) u (y s) h b)
      (dS₁ (K r) u v (y r) du dv - (a*S₁ (y r)+b*S₂ (K r) u (y r))) r ∧
    HasDerivAt (fun s => T₂ s (K s) u (y s) h b)
      (dS₂ (K r) u v (y r) du dv - (c*S₁ (y r)+(-a)*S₂ (K r) u (y r))) r := by
  subst du dv
  let W := fun s => Y (K s) u v
  have hy := in_radius hk hp
  have hn : W r ≠ 0 := Y_ne hp
  have he : W r ^ 2 = 1-4*K r*v-4*(K r)^2*u^4 := Y_curve hp
  have hh := (((hasDerivAt_id' r).neg).mul
    ((((hk.const_mul 4).mul_const (u^3)).mul_const b).const_sub h)).div hy hn
  have hg := ((hk.mul_const (u^3)).mul hh).add
    ((((hasDerivAt_id' r).mul_const (u^2)).mul hy).mul_const b)
  unfold W at he hn
  have hq : K r = r*dk/4 := by linarith
  dsimp only
  constructor
  · convert! hh using 1
    simp only [Pi.mul_apply,Pi.neg_apply,dS₁,S₁,S₂]
    field_simp
    rw [he,hq]
    ring
  convert! hg using 1
  simp only [Pi.mul_apply,Pi.div_apply,Pi.neg_apply,dS₁,dS₂,S₁,S₂]
  field_simp
  rw [he,hq]
  ring

end Stability.Period.Branch
