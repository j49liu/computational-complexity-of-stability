import Stability.AppendixD.Compiler.Trig
import Stability.AppendixD.ChosenClock

/-!
# Cancelling the endpoint denominators

The product has one factor for each endpoint. In the summand at an
endpoint we omit that factor before evaluating on the stopped clock.
-/
noncomputable section
namespace Stability.Isolation.Compiler.Factors
open Offsets Clock Clock.Grid Real Finset
variable {f g : Test} (p : Plan f g)

def d (j : Endpoint p.m) (e : ℕ) (s t : ℝ) :=
  value e s (p.R j)^2 * sin ((t-cut j)/2)^2 +
  (coeffAt j ^ 2 / 4) * s^(2*p.K) * cos ((t-cut j)/2)^2

def n (j : Endpoint p.m) (e : ℕ) (s : ℝ) :=
  (-coeffAt j/2) * value e s (p.R j)^2

def productAt (I : Finset (Endpoint p.m)) (e : ℕ) (s t : ℝ) :=
  ∏ j ∈ I, d p j e s t

def sumAt (e : ℕ) (s t : ℝ) :=
  ∑ j : Endpoint p.m, n p j e s * productAt p (univ.erase j) e s t

def D : Angular := fun e s t _ => productAt p univ e s t * denominator p.m (10^6) t
def E : Angular := fun e s t _ => sumAt p e s t * denominator p.m (10^6) t
def F : Angular := fun e s t u => productAt p univ e s t * numerator p.m t * sin u
def L : Angular := fun e s t u => productAt p univ e s t * numerator p.m t * cos (2*u)

variable {p} (z : p.Choice)

theorem coeff_ne {m : ℕ} (j : Endpoint m) : coeffAt j ≠ 0 := by
  rcases j with ⟨i,_|_⟩
  · exact (coeffAt_pole i).ne
  exact (coeffAt_zero i).ne'

theorem h_component (j : Endpoint p.m) :
    AngularPoly z.code (fun _ _ t _ => cos t * cosQ j + sin t * sinQ j) :=
  (AngularPoly.cos_t.mul (.rat _)).add (AngularPoly.sin_t.mul (.rat _))

theorem d_poly (j : Endpoint p.m) :
    AngularPoly z.code (fun e s t _ => d p j e s t) := by
  have hs : AngularPoly z.code (fun _ _ t _ => sin ((t-cut j)/2)^2) := by
    refine ((AngularPoly.one.sub (h_component z j)).mul (.rat (1/2))).congr ?_
    intro _ _ t _
    rw [sin_half_sq]
    push_cast
    ring
  have hc : AngularPoly z.code (fun _ _ t _ => cos ((t-cut j)/2)^2) := by
    refine ((AngularPoly.one.add (h_component z j)).mul (.rat (1/2))).congr ?_
    intro _ _ t _
    rw [cos_half_sq]
    push_cast
    ring
  have hb : AngularPoly z.code (fun _ _ _ _ => coeffAt j ^ 2 / 4) := by
    refine (AngularPoly.rat (coeffQ j ^ 2 / 4)).congr fun _ _ _ _ => ?_
    push_cast
    rw [cast_coeffQ]
  exact (((AngularPoly.formula z.primitive.to_comp (p.R j)).pow 2).mul hs).add
    ((hb.mul ((AngularPoly.param z.primitive.to_comp).pow (2*p.K))).mul hc)

theorem n_poly (j : Endpoint p.m) :
    AngularPoly z.code (fun e s _ _ => n p j e s) := by
  have hb : AngularPoly z.code (fun _ _ _ _ => -coeffAt j / 2) := by
    simpa using AngularPoly.rat (c := z.code) (-coeffQ j / 2)
  exact hb.mul ((AngularPoly.formula z.primitive.to_comp (p.R j)).pow 2)

theorem product_poly (I : Finset (Endpoint p.m)) :
    AngularPoly z.code (fun e s t _ => productAt p I e s t) :=
  AngularPoly.prod I (fun j e s t _ => d p j e s t) (d_poly z)

theorem sum_poly : AngularPoly z.code (fun e s t _ => sumAt p e s t) :=
  AngularPoly.sum univ (fun j e s t _ => n p j e s * productAt p (univ.erase j) e s t)
    (fun j => (n_poly z j).mul (product_poly z _))

theorem weight_den_poly :
    AngularPoly z.code (fun _ _ t _ => denominator p.m (10^6) t) := by
  refine (AngularPoly.trig (denominatorPoly p.m (10^6))).congr fun _ _ t _ => ?_
  rw [read_denominator]
  norm_num

theorem weight_num_poly : AngularPoly z.code (fun _ _ t _ => numerator p.m t) := by
  simpa only [read_numerator] using AngularPoly.trig (c := z.code) (numeratorPoly p.m)

theorem d_clear : AngularPoly z.code (D p) := (product_poly z _).mul (weight_den_poly z)
theorem e_clear : AngularPoly z.code (E p) := (sum_poly z).mul (weight_den_poly z)
theorem f_clear : AngularPoly z.code (F p) :=
  ((product_poly z _).mul (weight_num_poly z)).mul .sin_u
theorem l_clear : AngularPoly z.code (L p) :=
  ((product_poly z _).mul (weight_num_poly z)).mul .cos_two_u

end Stability.Isolation.Compiler.Factors
