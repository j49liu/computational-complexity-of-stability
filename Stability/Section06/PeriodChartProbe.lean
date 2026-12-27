import Stability.Section06.PeriodChartField
import Stability.Section07.Probe

/-! # A polynomial probe for the cleared chart field

The input parameter of the four-dimensional lift is unused by these
three-variable polynomials. Its later specialization has no effect on
the derivative or the orientation of the marker. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross
open Radial.Lift (Probe readAt)
open Radial.Lift.Transport (Ray)

def promote (p : Poly) : Radial.Lift.Polynomial := MvPolynomial.rename some p

theorem read_promote (a : ℝ) (x : U) (p : Poly) : readAt a x (promote p) = read p x := by
  rw [readAt,promote,MvPolynomial.eval₂Hom_rename]
  rfl

def probe (H : Fin 3 → Poly) (R W : Poly) : Probe :=
  ⟨fun i => promote (H i),promote R,promote W⟩

variable (H : Fin 3 → Poly) (R W : Poly) (a : ℝ) (x : U)

theorem probe_q : (probe H R W).Q a = Cross.marker R W := by
  funext x
  simp only [Probe.Q,Probe.complex,probe,read_promote,Cross.marker]

theorem probe_field : Probe.field (probe H R W).G a x = eval (boost R W H) x := by
  funext i
  simp [Probe.field,Probe.G,Probe.normSq,probe,read_promote,eval,boost,read]

def diff (H : Fin 3 → Poly) (P : Poly) : Poly := ∑ i, MvPolynomial.pderiv i P * H i

theorem promote_diff (P : Poly) :
    Probe.diff (fun i => promote (H i)) (promote P) = promote (diff H P) := by
  simp only [diff,Probe.diff,promote,map_sum,map_mul,MvPolynomial.pderiv_rename
    (show Function.Injective (@some (Fin 3)) from fun _ _ h => Option.some.inj h)]

theorem read_diff (P : Poly) :
    read (diff H P) x = fderiv ℝ (read P) x (eval H x) := by
  rw [row_apply]
  simp only [row,dotProduct,read_partial,eval,diff,read,map_sum,map_mul]

theorem probe_vertical :
    readAt a x (Probe.diff (probe H R W).F (probe H R W).Y) =
      fderiv ℝ (read W) x (eval H x) := by
  rw [probe,promote_diff,read_promote,read_diff]

def angular (H : Fin 3 → Poly) (R W : Poly) : Poly :=
  (R^2+W^2)*(R*diff H W-W*diff H R)

theorem probe_g : (probe H R W).g = promote (angular H R W) := by
  simp only [Probe.g,probe,Probe.normSq,promote_diff]
  simp only [angular,promote,map_mul,map_add,map_sub,map_pow]

theorem angular_zero (hq : Cross.marker R W x = 0) :
    eval (boost R W H) x = 0 ∧ read (angular H R W) x = 0 := by
  refine ⟨by simp [eval_boost,hq],?_⟩
  have h := (probe H R W).zero 0 x (by rwa [probe_q])
  rwa [probe_g,read_promote] at h

theorem angular_formula :
    read (angular H R W) x =
      (fderiv ℝ (Cross.marker R W) x (eval (boost R W H) x) / Cross.marker R W x).im := by
  by_cases hq : Cross.marker R W x = 0
  · simp [(angular_zero H R W x hq).2,hq]
  have h := (probe H R W).chain_rule 0 x
  rw [probe_q,probe_field] at h
  rw [h,mul_div_cancel_right₀ _ hq,Probe.H,Probe.im,probe_g,read_promote]

theorem angular_up (hr : Ray (Cross.marker R W x))
    (hp : 0 < fderiv ℝ (read W) x (eval H x)) : 0 < read (angular H R W) x := by
  have h := (probe H R W).up 0 x (by rwa [probe_q]) (by rwa [probe_vertical])
  rwa [probe_g,read_promote] at h

end Stability.Period.Routing.Chart
