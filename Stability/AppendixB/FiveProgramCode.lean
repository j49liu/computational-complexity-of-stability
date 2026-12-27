import Stability.AppendixB.FiveProgramSeries

/-! # Rational queries for the five-dimensional Taylor program

The scalar coefficient is a product of a dyadic coefficient, two
binomial coefficients, two signs (possibly zero), a power and an
inverse factorial. Only one stage of the array is inspected. -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Euler Scalar Numeric Complex
open Plane.Escape (coords)
open Resonance.Compiler (direction direction_pr direction_spec)

def code (k e : ℕ) (r : Multi 3) : QCode :=
  let n := number r
  let l := r.2 0
  if active k e n ∧ r.2 1 + r.2 2 = 2 then
    mulQ (mulQ (mulQ (mulQ (mulQ (mulQ
      (invQ (natQ (2^(n^2)))) (natQ (n.choose r.1.1))) (natQ (Nat.choose 2 (r.2 1))))
      (direction (phase r)).1) (direction l).1) (natQ ((row n)^l)))
      (invQ (natQ l.factorial))
  else natQ 0

theorem number_pr : Primrec number :=
  Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)

theorem pos_pr (i : Fin 3) : Primrec (fun r : Multi 3 => r.2 i) :=
  Primrec.fin_app.comp .snd (.const i)

theorem phase_pr : Primrec phase :=
  Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.nat_mul.comp (.const 3) (pos_pr 2))

theorem code_pr (k : ℕ) : Primrec₂ (code k) := by
  have hn := number_pr.comp (Primrec.snd (α := ℕ))
  have hl := (pos_pr 0).comp (Primrec.snd (α := ℕ))
  have hh := PrimrecPred.and ((active_pr k).comp .fst hn)
    (Primrec.eq.comp ((Primrec.nat_add.comp (pos_pr 1) (pos_pr 2)).comp .snd) (.const 2))
  exact Primrec.ite hh (mulQ_pr.comp (mulQ_pr.comp (mulQ_pr.comp (mulQ_pr.comp
    (mulQ_pr.comp (mulQ_pr.comp (invQ_pr.comp (natQ_pr.comp (power_pr.comp (.const 2)
      (power_pr.comp hn (.const 2))))) (natQ_pr.comp (Jet.choose.comp hn
        (Primrec.fst.comp (Primrec.fst.comp .snd)))))
      (natQ_pr.comp (Jet.choose.comp (.const 2) ((pos_pr 1).comp .snd))))
      (Primrec.fst.comp (direction_pr.comp (phase_pr.comp .snd))))
      (Primrec.fst.comp (direction_pr.comp hl)))
      (natQ_pr.comp (power_pr.comp (row_pr.comp hn) hl)))
      (invQ_pr.comp (natQ_pr.comp (Plane.Taylor.factorial_pr.comp hl)))) (.const _)

theorem code_value (k e : ℕ) (r : Multi 3) : val (code k e r) = factor k e r := by
  by_cases ha : active k e (number r) <;> by_cases hr : r.2 1 + r.2 2 = 2 <;>
    simp [code,factor,raw,amplitude,ha,hr,(direction_spec _).1,div_eq_mul_inv]

def axis : VectorCode 3 :=
  ((Poly.zeroVec 3).1,![natQ 1,natQ 0,natQ 0])

def vector : ℝ →L[ℝ] Space 3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (Power.read axis)

theorem axis_value : Power.read axis = (0,![1,0,0]) := by
  refine Prod.ext ?_ ?_
  · change (Power.read (Poly.zeroVec 3)).1 = 0
    simp
  funext i
  fin_cases i <;> simp [axis,Power.read]

theorem axis_norm : ‖Power.read axis‖ = 1 := by
  rw [axis_value,Prod.norm_def,norm_zero]
  have h : ‖(![1,0,0] : Fin 3 → ℝ)‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1,0,0] : Fin 3 → ℝ) 0
  rw [h,max_eq_right zero_le_one]

def forcing (k e : ℕ) (r : Multi 3) := ExpList.times (code k e r) axis

theorem forcing_pr (k : ℕ) : Primrec₂ (forcing k) :=
  (ExpList.times_pr 3).comp (code_pr k) (.const _)

theorem read_forcing (k e : ℕ) (r : Multi 3) :
    Power.read (forcing k e r) = vector (factor k e r) := by
  rw [forcing,ExpList.read_times,code_value]
  rfl

theorem norm_forcing (k e : ℕ) (r : Multi 3) :
    ‖Power.read (forcing k e r)‖ = |factor k e r| := by
  rw [forcing,ExpList.read_times,code_value,norm_smul,axis_norm,mul_one,Real.norm_eq_abs]

theorem low_forcing (k e : ℕ) (r : Multi 3) (hr : degree r ≤ k) :
    Power.read (forcing k e r) = 0 := by
  have h : ¬ active k e (number r) := by
    intro h
    have ht := active_pos h
    unfold number at ht
    unfold degree at hr
    omega
  simp [forcing,ExpList.read_times,code,h]

theorem response (k e : ℕ) (z w : ℂ) (y : ℝ) :
    HasSum (fun r => monomial (chart ((z,w),y)) r • Power.read (forcing k e r))
      (vector (output k e z w y)) := by
  apply ((scalar_sum k e z w y).mapL vector).congr_fun
  intro r
  rw [read_forcing,← map_smul]
  rfl

theorem force_tail (k e R d : ℕ) :
    AbsoluteTail (fun r => Power.read (forcing k e r)) R d (bound (2*R)+d) := by
  intro s hs
  let M := bound (2*R)
  have hM : (M:ℝ) ≤ (2:ℝ)^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^M)
  rw [mul_one]
  obtain ⟨ha,hb⟩ := weighted k e (2*R)
  refine le_trans ?_ (((ha.sum_le_tsum s (fun _ _ => by positivity)).trans hb).trans hM)
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [norm_forcing]
  calc
    _ = (2:ℝ)^(M+d) * ((R:ℝ)^degree r * |factor k e r|) := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^degree r * ((R:ℝ)^degree r * |factor k e r|) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hs r hr)) (by positivity)
    _ = _ := by push_cast; rw [mul_pow,mul_assoc]

end Stability.Five.Program
