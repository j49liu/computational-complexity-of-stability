import Stability.Section06.PeriodDerivative
import Stability.Section05.PeriodExtension
import Stability.Section05.PeriodTransport

/-! # The pullback of the period equation in the three-dimensional chart

The same formulas apply on both sheets and at the cuts. Each radius
has its own value of k. The homogeneous matrix acts just once and the
two inhomogeneous columns add.
-/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Extension

abbrev Z := Point Output
abbrev State := Jet (Fin 3) Z × Jet (Fin 3) ℝ × Jet (Fin 3) ℝ

def state (F : U → Z) (X Y : U → ℝ) (x : U) : State :=
  (jet F x,jet X x,jet Y x)

def force (z dz : Z) (i j : Output) (k : ℝ) : ℝ :=
  first (z i) k (z j) (z .angle) (z .base) (dz i) (dz j) (dz .angle) (dz .base)

def force₂ (z dz : Z) (i j : Output) (k : ℝ) : ℝ :=
  second (z i) k (z j) (z .angle) (z .base) (dz i) (dz j) (dz .angle) (dz .base)

def law (z dz : Z) : Law :=
  let k := z .radius₁ ^ 4
  let l := z .radius₂ ^ 4 / 4
  let B := beta (z .angle) (z .base) (dz .angle) (dz .base)
  ⟨-H (z .angle) (z .base) (dz .angle) (dz .base) / 4,
    B,z .angle ^ 2 / 4 * B,
    force z dz .radius₁ .ordinate₁ k + force z dz .radius₂ .ordinate₂ l,
    force₂ z dz .radius₁ .ordinate₁ k + force₂ z dz .radius₂ .ordinate₂ l⟩

/-- The two entries of dX − (F* M)X − F* (B¹ + B²), evaluated on v. -/
def residual (s : State) (v : U) : ℝ × ℝ :=
  let T := law s.1.1 (s.1.2 v)
  let x := s.2.1.1
  let y := s.2.2.1
  (s.2.1.2 v - T.row₁ x y,s.2.2.2 v - T.row₂ x y)

private theorem combine_force (z w v : Z) (c : ℝ) (i j : Output) (k : ℝ) :
    force z (w+c • v) i j k = force z w i j k + c * force z v i j k := by
  simp only [force,first,H,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem combine_force₂ (z w v : Z) (c : ℝ) (i j : Output) (k : ℝ) :
    force₂ z (w+c • v) i j k = force₂ z w i j k + c * force₂ z v i j k := by
  have he (u : Z) : force₂ z u i j k = k * z .angle ^ 3 * force z u i j k +
      z i * z .angle ^ 2 * z j * beta (z .angle) (z .base) (u .angle) (u .base) := rfl
  simp only [he,combine_force,beta,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem combine (s : State) (v w : U) (c : ℝ) :
    residual s (v + c • w) = residual s v + c • residual s w := by
  simp only [residual,law,Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,map_add,map_smul,
    combine_force,combine_force₂,H,beta,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Prod.smul_mk,Prod.mk_add_mk]
  apply Prod.ext <;> dsimp only <;> ring

def forms (s : State) : U →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := residual s
      map_add' := fun v w => by simpa only [one_smul] using combine s v w 1
      map_smul' := fun c v => by
        have hz : residual s 0 = 0 := by
          have h := combine s 0 0 1
          simpa only [smul_zero,one_smul,zero_add,left_eq_add] using h
        simpa [hz] using combine s 0 v c }

def omega₁ (s : State) : Form := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (forms s)
def omega₂ (s : State) : Form := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (forms s)

theorem omega₁_apply (s : State) (v : U) :
    omega₁ s v = s.2.1.2 v - (law s.1.1 (s.1.2 v)).row₁ s.2.1.1 s.2.2.1 := rfl

theorem omega₂_apply (s : State) (v : U) :
    omega₂ s v = s.2.2.2 v - (law s.1.1 (s.1.2 v)).row₂ s.2.1.1 s.2.2.1 := rfl

end Stability.Period.Routing.Chart
