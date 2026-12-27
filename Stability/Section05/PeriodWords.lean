import Stability.Section04.AngleInspection

/-! # The algebra of the three period actions (Sections 4–6)

The analytic computation of the pole transports is separate. Here the determinant
and trace data of the two pole loops determine the real trace. We then give
explicit finite words in the six oriented loops that implement both kinds of
transfer on *all* real inputs. -/
noncomputable section
namespace Stability.Period
open Matrix

private theorem square_unipotent (U : Matrix (Fin 2) (Fin 2) ℂ)
    (h : U.trace = 2) (hd : U.det = 1) :
    U * U = (2 : ℂ) • U - 1 := by
  rw [Matrix.trace_fin_two] at h
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination U 0 0 * h - hd
  · linear_combination U 0 1 * h
  · linear_combination U 1 0 * h
  · linear_combination U 1 1 * h - hd

/-- The switches of the initial ray reverse the order of the two loops.
By cyclicity the trace of UW WU is that of W² U². -/
theorem switched_trace (U W : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.trace = 2) (hW : W.trace = 2)
    (dU : U.det = 1) (dW : W.det = 1) (h : (U * W).trace = 0) :
    ((U * W) * (W * U)).trace = -6 := by
  rw [← mul_assoc, trace_mul_cycle (U * W) W U, ← mul_assoc U U W,
    mul_assoc (U * U) W W, square_unipotent U hU dU, square_unipotent W hW dW]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hU, hW, h]
  norm_num

/-- The extra minus sign is the change of sheet of the square root in
the gauge transformation. The last hypothesis records the reflection
symmetry of the real loop. -/
theorem real_loop_matrix (U W : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : U.trace = 2) (hW : W.trace = 2)
    (dU : U.det = 1) (dW : W.det = 1) (h : (U * W).trace = 0)
    (hgauge : (A.trace : ℂ) = -((U * W) * (W * U)).trace)
    (hd : A.det = 1) (href : A 0 0 = A 1 1) :
    A 0 0 = 3 ∧ A 1 1 = 3 ∧ A 0 1 * A 1 0 = 8 := by
  rw [switched_trace U W hU hW dU dW h, neg_neg] at hgauge
  have ha : A.trace = 6 := by exact_mod_cast hgauge
  rw [Matrix.trace_fin_two] at ha
  have h₀ : A 0 0 = 3 := by linarith
  have h₁ : A 1 1 = 3 := by linarith
  rw [Matrix.det_fin_two, h₀, h₁] at hd
  exact ⟨h₀, h₁, by linarith⟩

def rho : ℝ := 3 + 2 * √2

theorem one_lt_rho : 1 < rho := by
  unfold rho
  linarith [Real.sqrt_nonneg 2]

theorem rho_inv : rho⁻¹ = 3 - 2 * √2 := by
  apply inv_eq_of_mul_eq_one_right
  unfold rho
  linear_combination -4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem exists_base (b η : ℝ) (hη : 0 < η) :
    ∃ m : ℕ, 1000 < rho ^ m ∧ b / (rho ^ m - 1) < η / 10 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 1000 (1 + 10*b/η)) one_lt_rho
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  refine ⟨m,h₁, (div_lt_iff₀ (by linarith : 0 < rho ^ m - 1)).mpr ?_⟩
  have h₃ := (div_lt_iff₀ hη).mp (show 10*b/η < rho ^ m - 1 by linarith)
  linarith

/-- Coefficients of the affine actions, including the center (P,0)
and the first oval translation (p,0). -/
structure Actions where
  P : ℝ
  p : ℝ
  b : ℝ
  c : ℝ
  hp : 0 < p
  hc : 0 < c
  hbc : b*c = 8

inductive Loop
  | base | back | first | unfirst | second | unsecond

namespace Actions
open Loop
variable (a : Actions)

def code (l r : ℝ) : ℝ × ℝ :=
  (a.P + 2 * √2 * a.p * (l + r), a.p * a.c * (l - r))

def decode (x : ℝ × ℝ) : ℝ × ℝ :=
  let s := (x.1 - a.P) / (2 * √2 * a.p)
  let d := x.2 / (a.p * a.c)
  ((s+d)/2,(s-d)/2)

theorem decode_code (l r : ℝ) : a.decode (a.code l r) = (l,r) := by
  have hp := a.hp
  have hc := a.hc
  simp only [decode, code, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem code_decode (x : ℝ × ℝ) :
    a.code (a.decode x).1 (a.decode x).2 = x := by
  have hp := a.hp
  have hc := a.hc
  ext <;> simp only [code, decode] <;> field_simp <;> ring

def step (x : ℝ × ℝ) : Loop → ℝ × ℝ
  | base => (a.P + 3*(x.1-a.P) + a.b*x.2, a.c*(x.1-a.P) + 3*x.2)
  | back => (a.P + 3*(x.1-a.P) - a.b*x.2, -a.c*(x.1-a.P) + 3*x.2)
  | first => (x.1+a.p, x.2)
  | unfirst => (x.1-a.p, x.2)
  | second => (x.1+√2*a.p, x.2)
  | unsecond => (x.1-√2*a.p, x.2)

theorem base_code (l r : ℝ) :
    a.step (a.code l r) base = a.code (rho*l) (rho⁻¹*r) := by
  rw [rho_inv]
  simp only [code, step, rho, Prod.mk.injEq]
  constructor
  · linear_combination a.p*(l-r)*a.hbc -
      4*a.p*(l-r)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · ring

theorem back_code (l r : ℝ) :
    a.step (a.code l r) back = a.code (rho⁻¹*l) (rho*r) := by
  rw [rho_inv]
  simp only [code, step, rho, Prod.mk.injEq]
  constructor
  · linear_combination -(a.p*(l-r))*a.hbc +
      4*a.p*(l-r)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · ring

def run (w : List Loop) (x : ℝ × ℝ) := w.foldl a.step x

theorem run_append (w v : List Loop) (x : ℝ × ℝ) :
    a.run (w ++ v) x = a.run v (a.run w x) := List.foldl_append


/-- The four orientations of the individual unit translations. They
use the same first three moves to produce a translate by ±A p. -/
def unitWord : Bool → Bool → List Loop
  | true, true => [back,first,base,unfirst,unfirst,unfirst,second,second]
  | true, false => [back,unfirst,base,first,first,first,unsecond,unsecond]
  | false, true => [back,unfirst,base,first,first,first,second,second]
  | false, false => [back,first,base,unfirst,unfirst,unfirst,unsecond,unsecond]

theorem unit_action (l r : ℝ) (left pos : Bool) :
    a.run (unitWord left pos) (a.code l r) =
      a.code (l + if left then (if pos then 1 else -1) else 0)
             (r + if left then 0 else (if pos then 1 else -1)) := by
  cases left <;> cases pos <;>
    simp only [unitWord, run, List.foldl_cons, List.foldl_nil, step, code, Prod.mk.injEq,
      Bool.false_eq_true, ite_false, ite_true]
  all_goals
    constructor
    · linear_combination -(2 * √2 * a.p * (l+r)) * a.hbc
    · linear_combination -(a.p * a.c * (l-r)) * a.hbc

def repetitions (w : List Loop) : ℕ → List Loop
  | 0 => []
  | n+1 => repetitions w n ++ w

theorem digit_action (l r : ℝ) (left pos : Bool) (d : ℕ) :
    a.run (repetitions (unitWord left pos) d) (a.code l r) =
      a.code (l + if left then (if pos then (d:ℝ) else -(d:ℝ)) else 0)
             (r + if left then 0 else (if pos then (d:ℝ) else -(d:ℝ))) := by
  induction d with
  | zero => simp [repetitions, run]
  | succ d ih =>
    rw [repetitions,run_append,ih,unit_action]
    cases left <;> cases pos <;> simp <;> congr 1 <;> ring

theorem dilate_action (l r : ℝ) (m : ℕ) :
    a.run (repetitions [base] m) (a.code l r) =
      a.code (rho ^ m * l) (r / rho ^ m) := by
  induction m with
  | zero => simp [repetitions,run]
  | succ m ih =>
    rw [repetitions,run_append,ih]
    change a.step _ base = _
    rw [base_code, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    congr 1 <;> ring

theorem contract_action (l r : ℝ) (m : ℕ) :
    a.run (repetitions [back] m) (a.code l r) =
      a.code (l / rho ^ m) (rho ^ m * r) := by
  induction m with
  | zero => simp [repetitions,run]
  | succ m ih =>
    rw [repetitions,run_append,ih]
    change a.step _ back = _
    rw [back_code, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    congr 1 <;> ring

def transferWord (left : Bool) (m d e : ℕ) : List Loop :=
  repetitions (unitWord (!left) true) e ++
  repetitions [if left then base else back] m ++
  repetitions (unitWord left false) d

/-- A single prescribed word carries out the desired replacement for
every real pair of stack codes, independently of any digit test. -/
theorem transfer_left (l r : ℝ) (m d e : ℕ) :
    a.run (transferWord true m d e) (a.code l r) =
      a.code (Angle.pop (rho ^ m) d l) (Angle.push (rho ^ m) e r) := by
  simp [transferWord,run_append,digit_action,dilate_action,Angle.pop,Angle.push,
    sub_eq_add_neg]

theorem transfer_right (l r : ℝ) (m d e : ℕ) :
    a.run (transferWord false m d e) (a.code l r) =
      a.code (Angle.push (rho ^ m) e l) (Angle.pop (rho ^ m) d r) := by
  simp [transferWord,run_append,digit_action,contract_action,Angle.pop,Angle.push,
    sub_eq_add_neg]

def kappa := -a.p * a.c

theorem kappa_neg : a.kappa < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos a.hp) a.hc

theorem second_coordinate (l r : ℝ) : (a.code l r).2 = a.kappa * (r-l) := by
  simp only [code,kappa]
  ring

theorem exists_calibration (δ : ℝ) (hδ : 0 < δ) :
    ∃ c₀ : ℚ, |(c₀:ℝ) * a.kappa - 1| < δ/500 := by
  have hk := a.kappa_neg
  have h : (1+δ/500) / a.kappa < (1-δ/500) / a.kappa :=
    (div_lt_iff_of_neg hk).mpr (by rw [div_mul_cancel₀ _ hk.ne]; linarith)
  obtain ⟨c,h₁,h₂⟩ := exists_rat_btwn h
  refine ⟨c,abs_lt.mpr ?_⟩
  constructor <;> linarith [(div_lt_iff_of_neg hk).mp h₁,(lt_div_iff_of_neg hk).mp h₂]

/-- The signed observation after a connector on the inspection plane.
The parameter s is the factor V^(1/4). -/
theorem inspect {R η δ u v s : ℝ} {c₀ : ℚ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hη : η < δ/1000) (hu : |u| ≤ η) (hv : |v| ≤ η)
    (hc : |(c₀:ℝ) * a.kappa - 1| < δ/500)
    (hs : |s - 1| < δ/500) (w : List ℕ) :
    let X := a.code (Angle.encode R (w ++ [1]) u) (Angle.encode R (w ++ [2]) v)
    |(c₀:ℝ) * (s * X.2) / Angle.scale 1 R w.length - 1| < δ/40 := by
  let D := (c₀:ℝ) * a.kappa * s
  have hD : |D / 1 - 1| < δ/100 := by
    rw [div_one,show D - 1 = ((c₀:ℝ) * a.kappa - 1) * s + (s - 1) by unfold D; ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul]
    have hb : |s| < 2 := abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp hs).1,
      (abs_lt.mp hs).2])
    linarith [mul_lt_mul_of_pos_left hb hδ,
      mul_le_mul_of_nonneg_right hc.le (abs_nonneg s)]
  dsimp only
  apply Angle.inspection hR zero_lt_one hδ hδ' hη hu hv hD w
  rw [second_coordinate]
  set L := Angle.encode R (w ++ [1]) u
  set T := Angle.encode R (w ++ [2]) v
  have hlt : L - T < 0 := by
    unfold L T
    rw [Angle.sentinel]
    apply div_neg_of_neg_of_pos _ (pow_pos hR _)
    linarith [(abs_le.mp hu).2,(abs_le.mp hv).1]
  have hp : 0 < D := by linarith [(abs_lt.mp hD).1]
  rw [abs_of_neg (mul_neg_of_pos_of_neg hp hlt)]
  unfold D
  ring

end Actions
end Stability.Period
