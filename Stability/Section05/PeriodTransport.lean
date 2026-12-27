import Stability.Section05.Calculus
import Stability.Section05.PeriodWords

/-! # Linear and affine transport on a smooth strip

For a trace-free real two-row system we prove preservation of the
Wronskian, zero-data uniqueness, and invariance under a smooth homotopy
whose pulled-back coefficient fields satisfy the flatness equations.
The theorem uses the mixed-derivative assumption explicitly. -/
noncomputable section
namespace Stability.Period
open Set

/-- Trace-free system (a,b;c,-a) with inhomogeneous column (p,q). -/
structure Law where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ

namespace Law

def lin₁ (A : Law) (x y : ℝ) := A.a*x + A.b*y
def lin₂ (A : Law) (x y : ℝ) := A.c*x - A.a*y
def row₁ (A : Law) (x y : ℝ) := A.lin₁ x y + A.p
def row₂ (A : Law) (x y : ℝ) := A.lin₂ x y + A.q

abbrev segment := Icc (0 : ℝ) 1

def LinearSolution (T : ℝ → Law) (x y : ℝ → ℝ) : Prop :=
  ∀ t ∈ segment, HasDerivAt x ((T t).lin₁ (x t) (y t)) t ∧
    HasDerivAt y ((T t).lin₂ (x t) (y t)) t

def Solves (T : ℝ → Law) (x y : ℝ → ℝ) : Prop :=
  ∀ t ∈ segment, HasDerivAt x ((T t).row₁ (x t) (y t)) t ∧
    HasDerivAt y ((T t).row₂ (x t) (y t)) t

variable {T : ℝ → Law} {x y w z : ℝ → ℝ}

theorem Solves.difference (h : Solves T x y) (g : Solves T w z) :
    LinearSolution T (fun t => x t-w t) (fun t => y t-z t) := by
  intro t ht
  constructor
  · convert! (h t ht).1.sub (g t ht).1 using 1
    simp only [row₁,lin₁]
    ring
  · convert! (h t ht).2.sub (g t ht).2 using 1
    simp only [row₂,lin₂]
    ring

theorem LinearSolution.wronskian (h : LinearSolution T x y) (g : LinearSolution T w z) :
    x 0*z 0-y 0*w 0 = x 1*z 1-y 1*w 1 := by
  apply Angle.endpoints (f := fun t => x t*z t-y t*w t) zero_le_one
  intro t ht
  convert! (((h t ht).1.mul (g t ht).2).sub ((h t ht).2.mul (g t ht).1)) using 1
  simp only [lin₁,lin₂]
  ring

def Bounded (T : ℝ → Law) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ segment,
    |(T t).a| ≤ K ∧ |(T t).b| ≤ K ∧ |(T t).c| ≤ K

private theorem energy_estimate {A : Law} {K : ℝ}
    (hk : 0 ≤ K) (ha : |A.a| ≤ K) (hb : |A.b| ≤ K) (hc : |A.c| ≤ K) (X Y : ℝ) :
    -4*K*(X^2+Y^2)+2*X*A.lin₁ X Y+2*Y*A.lin₂ X Y ≤ 0 := by
  have hcross (b : ℝ) (h : |b| ≤ K) : 2*b*X*Y ≤ K*(X^2+Y^2) := by
    calc
      _ ≤ |2*b*X*Y| := le_abs_self _
      _ = |b| * (2 * |X| * |Y|) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        ring
      _ ≤ K*(X^2+Y^2) := by
        apply mul_le_mul h _ (by positivity) hk
        nlinarith [sq_nonneg (|X|-|Y|),sq_abs X,sq_abs Y]
  unfold lin₁ lin₂
  linarith [hcross _ hb,hcross _ hc,
    mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg X),
    mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg Y)]

theorem LinearSolution.zero_end (h : LinearSolution T x y) (hb : Bounded T)
    (hx : x 0 = 0) (hy : y 0 = 0) : x 1 = 0 ∧ y 1 = 0 := by
  obtain ⟨K,hk,hbound⟩ := hb
  let f := fun t => Real.exp (-4*K*t) * (x t ^ 2 + y t ^ 2)
  have hder (t : ℝ) (ht : t ∈ segment) :
      HasDerivAt f (Real.exp (-4*K*t) * (-4*K*(x t^2+y t^2) +
        2*x t*(T t).lin₁ (x t) (y t) + 2*y t*(T t).lin₂ (x t) (y t))) t := by
    have hs := ((hasDerivAt_id' t).const_mul (-4*K)).exp
    convert! hs.mul (((h t ht).1.pow 2).add ((h t ht).2.pow 2)) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.add_apply,Pi.pow_apply]
    ring
  have hm : AntitoneOn f segment := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨ha,hb,hc⟩ := hbound t (interior_subset ht)
    rw [(hder t (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (energy_estimate hk ha hb hc _ _)
  have hi := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f,hx,hy,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at hi
  have hz := nonpos_of_mul_nonpos_right hi (Real.exp_pos _)
  constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (y 1)]


/-- Coordinatewise derivative of a trace-free affine system. -/
structure Deriv (A : ℝ → Law) (D : Law) (t : ℝ) : Prop where
  a : HasDerivAt (fun u => (A u).a) D.a t
  b : HasDerivAt (fun u => (A u).b) D.b t
  c : HasDerivAt (fun u => (A u).c) D.c t
  p : HasDerivAt (fun u => (A u).p) D.p t
  q : HasDerivAt (fun u => (A u).q) D.q t

theorem Deriv.first {D : Law} {dx dy t : ℝ} (hd : Deriv T D t)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun u => (T u).row₁ (x u) (y u))
      (D.row₁ (x t) (y t) + (T t).lin₁ dx dy) t := by
  convert! ((hd.a.mul hx).add (hd.b.mul hy)).add hd.p using 1
  unfold row₁ lin₁
  ring

theorem Deriv.second {D : Law} {dx dy t : ℝ} (hd : Deriv T D t)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun u => (T u).row₂ (x u) (y u))
      (D.row₂ (x t) (y t) + (T t).lin₂ dx dy) t := by
  convert! ((hd.c.mul hx).sub (hd.a.mul hy)).add hd.q using 1
  unfold row₂ lin₂
  ring

/-- For the time and variation coefficients T,S, the derivatives dS,dT
mean ∂t S and ∂s T, respectively. -/
structure Flat (T S dS dT : Law) : Prop where
  a : dS.a - dT.a = T.b*S.c-S.b*T.c
  b : dS.b - dT.b = 2*(T.a*S.b-S.a*T.b)
  c : dS.c - dT.c = 2*(T.c*S.a-S.c*T.a)
  p : dS.p - dT.p = T.lin₁ S.p S.q - S.lin₁ T.p T.q
  q : dS.q - dT.q = T.lin₂ S.p S.q - S.lin₂ T.p T.q

/-- Differentiating the defect ∂s W − S W yields a homogeneous
solution of the time system. -/
theorem defect {S dS dT : ℝ → Law} (h : Solves T x y)
    (hs : ∀ t ∈ segment, Deriv S (dS t) t)
    (hflat : ∀ t ∈ segment, Flat (T t) (S t) (dS t) (dT t))
    (hw : ∀ t ∈ segment, HasDerivAt w
      ((dT t).row₁ (x t) (y t)+(T t).lin₁ (w t) (z t)) t)
    (hz : ∀ t ∈ segment, HasDerivAt z
      ((dT t).row₂ (x t) (y t)+(T t).lin₂ (w t) (z t)) t) :
    LinearSolution T (fun t => w t - (S t).row₁ (x t) (y t))
      (fun t => z t - (S t).row₂ (x t) (y t)) := by
  intro t ht
  obtain ⟨hx,hy⟩ := h t ht
  obtain ⟨ha,hb,hc,hp,hq⟩ := hflat t ht
  unfold lin₁ at hp
  unfold lin₂ at hq
  constructor
  · convert! (hw t ht).sub ((hs t ht).first hx hy) using 1
    simp only [row₁,row₂,lin₁,lin₂]
    linear_combination x t * ha + y t * hb + hp
  · convert! (hz t ht).sub ((hs t ht).second hx hy) using 1
    simp only [row₁,row₂,lin₁,lin₂]
    linear_combination x t * hc - y t * ha + hq


/-- The mixed derivative input for a smooth one-parameter family.
Parameter s labels the path and t runs along it. -/
def Mixed (X : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ segment, ∀ t ∈ segment,
    DifferentiableAt ℝ (fun a => X a t) s ∧
    HasDerivAt (fun b => deriv (fun a => X a b) s)
      (deriv (fun a => deriv (X a) t) s) t

def null : Law := ⟨0,0,0,0,0⟩

/-- Homotopy invariance on one smooth strip. The flatness equations
must hold for the pulled-back coefficients on the strip. Vanishing
of the variation coefficient at t=0 and t=1 expresses fixed ends. -/
theorem homotopy {T S dS dT : ℝ → ℝ → Law} {X Y : ℝ → ℝ → ℝ}
    (ht : ∀ s, Solves (T s) (X s) (Y s))
    (hb : ∀ s ∈ segment, Bounded (T s))
    (hs : ∀ s ∈ segment, ∀ t ∈ segment, Deriv (S s) (dS s t) t)
    (hv : ∀ s ∈ segment, ∀ t ∈ segment, Deriv (fun a => T a t) (dT s t) s)
    (hf : ∀ s ∈ segment, ∀ t ∈ segment, Flat (T s t) (S s t) (dS s t) (dT s t))
    (hx : Mixed X) (hy : Mixed Y) (h₀ : ∀ s, X s 0 = X 0 0 ∧ Y s 0 = Y 0 0)
    (he : ∀ s ∈ segment, S s 0 = null ∧ S s 1 = null) :
    X 0 1 = X 1 1 ∧ Y 0 1 = Y 1 1 := by
  have hz (s : ℝ) (h : s ∈ segment) :
      deriv (fun a => X a 1) s = 0 ∧ deriv (fun a => Y a 1) s = 0 := by
    let w := fun b => deriv (fun a => X a b) s
    let z := fun b => deriv (fun a => Y a b) s
    have hw : w 0 = 0 := by
      dsimp [w]
      rw [show (fun a => X a 0) = (fun _ : ℝ => X 0 0) from funext fun a => (h₀ a).1]
      exact deriv_const _ _
    have hzz : z 0 = 0 := by
      dsimp [z]
      rw [show (fun a => Y a 0) = (fun _ : ℝ => Y 0 0) from funext fun a => (h₀ a).2]
      exact deriv_const _ _
    have hd := defect (w := w) (z := z) (ht s) (hs s h) (hf s h)
      (fun t ht' => by
        have hm := (hx s h t ht').2
        rw [show (fun a => deriv (X a) t) =
            (fun a => (T a t).row₁ (X a t) (Y a t)) from
          funext fun a => (ht a t ht').1.deriv,
          ((hv s h t ht').first (hx s h t ht').1.hasDerivAt
            (hy s h t ht').1.hasDerivAt).deriv] at hm
        exact hm)
      (fun t ht' => by
        have hm := (hy s h t ht').2
        rw [show (fun a => deriv (Y a) t) =
            (fun a => (T a t).row₂ (X a t) (Y a t)) from
          funext fun a => (ht a t ht').2.deriv,
          ((hv s h t ht').second (hx s h t ht').1.hasDerivAt
            (hy s h t ht').1.hasDerivAt).deriv] at hm
        exact hm)
    have hfin := hd.zero_end (hb s h)
      (by simp [hw,(he s h).1,row₁,null,lin₁])
      (by simp [hzz,(he s h).1,row₂,null,lin₂])
    simpa [w,z,(he s h).2,row₁,row₂,null,lin₁,lin₂] using hfin
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  exact ⟨Angle.endpoints (f := fun a => X a 1) zero_le_one
    (fun s h => (hz s h).1 ▸ (hx s h 1 h1).1.hasDerivAt),
    Angle.endpoints (f := fun a => Y a 1) zero_le_one
    (fun s h => (hz s h).2 ▸ (hy s h 1 h1).1.hasDerivAt)⟩

end Law

/-- The second row on the inspection plane integrates exactly. -/
theorem connector {V X : ℝ → ℝ}
    (hV : ∀ t ∈ Law.segment, 0 < V t ∧ DifferentiableAt ℝ V t)
    (h₀ : V 0 = 1)
    (hX : ∀ t ∈ Law.segment, HasDerivAt X (X t * deriv V t / (4*V t)) t) :
    X 1 = (V 1)^(1/4 : ℝ) * X 0 := by
  have h (t : ℝ) (ht : t ∈ Law.segment) :
      HasDerivAt (fun u => X u / V u ^ (1/4:ℝ)) 0 t := by
    have hv := (hV t ht).1
    have hr := (hV t ht).2.hasDerivAt.rpow_const (p := (1/4:ℝ)) (Or.inl hv.ne')
    convert! (hX t ht).div hr (by dsimp; positivity) using 1
    rw [Real.rpow_sub_one hv.ne']
    field_simp
    ring
  have ht := Angle.endpoints (f := fun t => X t / V t ^ (1/4:ℝ)) zero_le_one h
  rw [h₀,Real.one_rpow,div_one] at ht
  have hv := (hV 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [(div_eq_iff (by positivity : V 1 ^ (1/4:ℝ) ≠ 0)).mp ht.symm, mul_comm]

/-- The observed difference on the perturbed plane is still proportional
to the difference of the recovered codes. -/
theorem Actions.plane_read (a : Actions) {l r : ℝ} {V X : ℝ → ℝ}
    (hV : ∀ t ∈ Law.segment, 0 < V t ∧ DifferentiableAt ℝ V t)
    (h₀ : V 0 = 1)
    (hX : ∀ t ∈ Law.segment, HasDerivAt X (X t * deriv V t / (4*V t)) t)
    (hx : X 0 = (a.code l r).2) :
    X 1 = a.kappa * (V 1)^(1/4 : ℝ) * (r-l) := by
  rw [connector hV h₀ hX,hx,a.second_coordinate]
  ring

end Stability.Period
