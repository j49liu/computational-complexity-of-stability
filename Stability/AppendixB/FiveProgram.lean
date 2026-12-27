import Stability.AppendixB.FiveProgramCode
import Stability.Section11.AverageAnalytic

/-! # The five-dimensional entire Taylor decoder in Theorem B.2

The first four real coordinates have a common cubic polynomial table.
We insert the scalar response as coordinate zero of the extra block.
Its first k homogeneous components vanish, so the same holds for
the derivatives of the response. -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Euler Scalar Numeric Complex
open Plane.Escape (coords)
open Resonance.Compiler (inject read_inject)

def damp : Poly.Table 2 :=
  [(((0,0),![3,0]),inject (negQ (natQ 1),natQ 0)),
   (((0,0),![1,2]),inject (negQ (natQ 1),natQ 0)),
   (((0,0),![2,1]),inject (natQ 0,negQ (natQ 1))),
   (((0,0),![0,3]),inject (natQ 0,negQ (natQ 1)))]

def base := Resonance.Compiler.fixed ++ damp

def fixed : Poly.Table 3 := base.map Padding.term

theorem damp_eq (z w : ℂ) :
    Poly.eval damp (coords z,coords w) = (0,coords (-↑(‖w‖^2) * w)) := by
  ext j <;> fin_cases j <;>
    simp [Poly.eval,damp,read_inject,monomial,Fin.prod_univ_two,
      ← normSq_eq_norm_sq,normSq_apply] <;> ring

theorem base_eq (z w : ℂ) :
    Poly.eval base (coords z,coords w) =
      (coords (I * ↑(‖z‖^2) * z),coords ((I - ↑(‖w‖^2)) * w)) := by
  have h : Poly.eval base (coords z,coords w) =
      Poly.eval Resonance.Compiler.fixed (coords z,coords w) +
      Poly.eval damp (coords z,coords w) := by simp [base,Poly.eval]
  rw [h,Resonance.Compiler.fixed_value,damp_eq,sub_mul,neg_mul,map_neg,map_sub]
  exact Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm

theorem chart_split (z w : ℂ) (y : ℝ) :
    Padding.split 2 (chart ((z,w),y)) = ((coords z,coords w),line y) := by
  unfold chart
  rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem vector_split (y : ℝ) : Padding.split 2 (vector y) = (0,line y) := by
  change Padding.split 2 (y • Power.read axis) = _
  rw [axis_value]
  change ((y • (0:Net.Pt),fun i : Fin 2 => y * ![1,0,0] i.succ),
    fun _ : Fin 1 => y * ![1,0,0] 0) = ((0,0),fun _ => y)
  simp
  funext i
  fin_cases i <;> simp

theorem decomposition (k e : ℕ) (z w : ℂ) (y : ℝ) :
    oscillator k e (chart ((z,w),y)) = Poly.eval fixed (chart ((z,w),y)) +
      vector (output k e z w y) := by
  apply (Padding.split 2).injective
  rw [← conjugate,field,chart_split,map_add,fixed,Padding.split_map,
    chart_split,vector_split,base_eq]
  simp

def coeff (k e : ℕ) (r : Multi 3) := Poly.plus (Poly.coeff fixed r) (forcing k e r)

theorem coeff_pr (k : ℕ) : Primrec₂ (coeff k) :=
  (Poly.plus_pr 3).comp ((Poly.coeff_pr 3).comp (.const fixed) .snd) (forcing_pr k)

theorem represents (k e : ℕ) (x : Space 3) :
    HasSum (fun r => monomial x r • Power.read (coeff k e r)) (oscillator k e x) := by
  obtain ⟨⟨⟨z,w⟩,y⟩,rfl⟩ := chart.surjective x
  rw [decomposition]
  apply ((Poly.represents fixed _).add (response k e z w y)).congr_fun
  intro r
  rw [coeff,Poly.read_plus,smul_add]

def cutoff (R d : ℕ) := max (Poly.bound fixed) (bound (2*R)+d)

theorem cutoff_pr : Primrec₂ cutoff :=
  Primrec.nat_max.comp (.const _)
    (Primrec.nat_add.comp (bound_pr.comp (Primrec.nat_mul.comp (.const 2) .fst)) .snd)

theorem tail (k e R d : ℕ) :
    AbsoluteTail (fun r => Power.read (coeff k e r)) R d (cutoff R d) := by
  intro s hs
  apply le_trans _ (force_tail k e R d s fun r hr => (max_le_iff.mp (hs r hr)).2)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only
  rw [coeff,Poly.read_plus,Poly.beyond _ _ (max_le_iff.mp (hs r hr)).1,zero_add]

def program (k : ℕ) : Power.Program 3 where
  coeff e r v := coeff k e r = v
  cutoff _ R d N := cutoff R d = N
  coeff_re := (Primrec.eq.comp
    ((coeff_pr k).comp .fst (Primrec.fst.comp .snd))
    (Primrec.snd.comp .snd)).computablePred.to_re
  cutoff_re := (Primrec.eq.comp
    (cutoff_pr.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

theorem name (k e : ℕ) :
    ExactName (program k) e (fun r => Power.read (coeff k e r)) (oscillator k e) := by
  refine ⟨represents _ _,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N h
  exact h ▸ tail k e R d

theorem zero (k e : ℕ) : oscillator k e 0 = 0 := by
  simp [oscillator,field,output]

theorem compile (k : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, Accepts (f e) (oscillator k e) := by
  obtain ⟨f,hf,h⟩ := Power.index (program k)
  exact ⟨f,hf,fun e => ⟨zero k e,_,h _ _ _ (name k e)⟩⟩

theorem common_jet (k e e' j : ℕ) (hj : j ≤ k) :
    iteratedFDeriv ℝ j (oscillator k e) 0 = iteratedFDeriv ℝ j (oscillator k e') 0 := by
  apply Average.derivatives_agree (name k e) (name k e')
  intro r hr
  rw [coeff,coeff,Poly.read_plus,Poly.read_plus,low_forcing _ _ _ (hr.trans_le hj),
    low_forcing _ _ _ (hr.trans_le hj)]

theorem locally_lipschitz (k e : ℕ) : LocallyLipschitz (field k e) := by
  have he : field k e = chart.symm ∘ oscillator k e ∘ chart := by
    funext x
    simp [oscillator]
  rw [he]
  exact chart.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
    ((name k e).locallyLipschitz.comp chart.toContinuousLinearMap.lipschitzWith.locallyLipschitz)

end Stability.Five.Program
