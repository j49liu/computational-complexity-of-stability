import Stability.Section11.PowerTests

/-! Evaluation of the coefficient tests after analytic substitution. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
  {c : E → Fin m → ℝ}

def assign (a : Fin m → ℝ) : QE.Env :=
  fun j => if h : j - 4 < m then a ⟨j-4,h⟩ else 0

@[simp] theorem coeffs_assign (a : Fin m → ℝ) : coeffs m (assign a) = a := by
  funext i
  simp [coeffs,assign]

theorem coordinate (hc : AnalyticAt ℝ c 0) (i : Fin m) :
    AnalyticAt ℝ (fun x => c x i) 0 :=
  ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).analyticAt _).fun_comp hc

theorem analytic_assign (hc : AnalyticAt ℝ c 0) (j : ℕ) :
    AnalyticAt ℝ (fun x => assign (c x) j) 0 := by
  by_cases h : j - 4 < m
  · simp only [assign,dite_eq_left h]
    exact coordinate hc _
  · simp only [assign,dite_eq_right h]
    exact analyticAt_const

theorem analytic_test (hc : AnalyticAt ℝ c 0) (p : QE.Row) :
    AnalyticAt ℝ (fun x => QE.read (assign (c x)) p) 0 := by
  have hv (l : List ℕ) : AnalyticAt ℝ (fun x => (l.map (assign (c x))).prod) 0 := by
    induction l with
    | nil => simp only [List.map_nil,List.prod_nil]; exact analyticAt_const
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (analytic_assign hc i).fun_mul ih
  induction p with
  | nil => simp only [QE.read_nil]; exact analyticAt_const
  | cons a l ih =>
    simp only [QE.read_cons,QE.mono]
    exact ((hv a.1).fun_mul analyticAt_const).fun_add ih

theorem analytic_monic (hc : AnalyticAt ℝ c 0) :
    AnalyticAt ℝ (fun z : E × ℝ => monic (c z.1) z.2) 0 := by
  apply (analyticAt_snd.fun_pow m).fun_add
  apply Finset.analyticAt_fun_sum (f := fun i (z : E × ℝ) => c z.1 i * z.2 ^ i.val)
  intro i _
  exact ((coordinate hc i).fun_comp (f := Prod.fst) (x := (0 : E × ℝ)) analyticAt_fst).fun_mul (analyticAt_snd.fun_pow _)


end Stability.PowerBound
