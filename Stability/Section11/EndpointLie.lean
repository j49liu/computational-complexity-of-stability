import Stability.Section11.EndpointFlow
import Mathlib.RingTheory.Polynomial.Basic

/-! Lie derivatives and the invariant algebraic set in Proposition 11.2.
The polynomial recurrence is over the rationals. Its evaluation gives a
homogeneous linear equation over the reals, coupled to the original field. -/
noncomputable section
namespace Stability.Endpoint
open Plane MvPolynomial Set

abbrev P (m : ℕ) := MvPolynomial (Fin m) ℚ
abbrev System (m : ℕ) := Fin m → P m
abbrev Point (m : ℕ) := Fin m → ℝ
variable {m k : ℕ}

def lie (X : System m) (p : P m) : P m := ∑ i, pderiv i p * X i

def energy (m : ℕ) : P m := ∑ i : Fin m, (MvPolynomial.X i) ^ 2

/-- Index zero is the energy itself. -/
def jet (X : System m) : ℕ → P m
  | 0 => energy m
  | j+1 => lie X (jet X j)

/-- A witness to stabilization at derivative number k+1. -/
def Relation (X : System m) (k : ℕ) (a : Fin (k+1) → P m) : Prop :=
  ∑ i, a i * jet X (i.val+1) = jet X (k+2)

/-- Hilbert's basis theorem applied to the ascending chain of initial
segments gives the finite identity searched for in the manuscript. -/
theorem stabilization (X : System m) : ∃ k a, Relation X k a := by
  let g (k : ℕ) (i : Fin (k+1)) := jet X (i.val+1)
  let I : ℕ →o Submodule (P m) (P m) :=
    ⟨fun k => Submodule.span (P m) (range (g k)),by
      intro i j h
      apply Submodule.span_mono
      rintro _ ⟨u,rfl⟩
      exact ⟨⟨u.val,lt_of_lt_of_le u.isLt (Nat.succ_le_succ h)⟩,rfl⟩⟩
  obtain ⟨k,h⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  have hm : jet X (k+2) ∈ I k := by
    rw [h (k+1) (Nat.le_succ k)]
    exact Submodule.subset_span (show jet X (k+2) ∈ range (g (k+1)) from
      ⟨Fin.last _,rfl⟩)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (P m)
    (v := g k) (x := jet X (k+2))).mp hm
  exact ⟨k,a,ha⟩

/-- Common real zeros of the first k+1 Lie derivatives. -/
def Zeros (X : System m) (k : ℕ) (x : Point m) : Prop :=
  ∀ i : Fin (k+1), aeval x (jet X (i.val+1)) = 0

private theorem eval_smooth (p : P m) :
    ContDiff ℝ 1 (fun x : Point m => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

private theorem lie_add (X : System m) (p q : P m) :
    lie X (p+q) = lie X p + lie X q := by
  simp only [lie,map_add,add_mul,Finset.sum_add_distrib]

private theorem lie_mul_X (X : System m) (p : P m) (i : Fin m) :
    lie X (p * MvPolynomial.X i) =
      lie X p * MvPolynomial.X i + p * X i := by
  simp only [lie,pderiv_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [pderiv_X_of_ne (Ne.symm h),mul_zero,zero_mul]
  simp

private theorem eval_deriv (X : System m) (p : P m) {γ : ℝ → Point m} {t : ℝ}
    (h : HasDerivWithinAt γ (fun i => aeval (γ t) (X i)) (Ici 0) t) :
    HasDerivWithinAt (fun u => aeval (γ u) p) (aeval (γ t) (lie X p)) (Ici 0) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [lie,pderiv_C,zero_mul,Finset.sum_const_zero,map_zero,aeval_C]
    exact hasDerivWithinAt_const _ _ _
  | add p q hp hq => simpa only [lie_add,map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [lie_mul_X,map_mul,map_add,aeval_X]
    exact hp.fun_mul (hasDerivWithinAt_pi.mp h i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {X : System m} {u : E ≃ₗᵢ[ℝ] Point m}
  {γ : ℝ → E} {x : E}

def Realizes (F : E → E) (u : E ≃ₗᵢ[ℝ] Point m) (X : System m) : Prop :=
  ∀ x i, u (F x) i = aeval (u x) (X i)

theorem Realizes.smooth (hr : Realizes F u X) : ContDiff ℝ 1 F := by
  have h : ContDiff ℝ 1 (fun x => u (F x)) := by
    apply contDiff_pi.mpr
    intro i
    simp only [hr _ _]
    exact (eval_smooth (X i)).comp u.toContinuousLinearEquiv.contDiff
  have hh : ContDiff ℝ 1 (fun x => u.symm (u (F x))) :=
    u.symm.toContinuousLinearEquiv.contDiff.comp h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hh

theorem Realizes.jet_deriv (hr : Realizes F u X) (hγ : ODE.Solves F x γ)
    (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => aeval (u (γ s)) (jet X j)) (aeval (u (γ t)) (jet X (j+1)))
      (Ici 0) t := by
  apply eval_deriv (γ := u ∘ γ)
  have hd := u.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hγ.2 t ht)
  have eq : u (F (γ t)) = (fun i => aeval (u (γ t)) (X i)) := funext (hr _)
  rw [← show u (F (γ t)) = (fun i => aeval ((u ∘ γ) t) (X i)) from eq]
  exact hd

private def companion (a : Fin (k+1) → P m) (w : Point m) (y : Point (k+1))
    (i : Fin (k+1)) :=
  if h : i.val < k then y ⟨i.val+1,Nat.succ_lt_succ h⟩
  else ∑ j, aeval w (a j) * y j

private def stack (X : System m) (k : ℕ) (w : Point m) (i : Fin (k+1)) :=
  aeval w (jet X (i.val+1))

private theorem step {a : Fin (k+1) → P m} (ha : Relation X k a) (w : Point m)
    (i : Fin (k+1)) :
    companion a w (stack X k w) i = aeval w (jet X (i.val+2)) := by
  unfold companion
  split
  · rfl
  · rename_i hi
    have heq : i.val = k := by omega
    unfold Relation at ha
    rw [heq,← ha,aeval_sum]
    simp only [map_mul,stack]

private theorem companion_smooth (u : E ≃ₗᵢ[ℝ] Point m)
    (a : Fin (k+1) → P m) :
    ContDiff ℝ 1 (fun z : E × Point (k+1) => companion a (u z.1) z.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold companion
  by_cases h : i.val < k
  · simp only [dite_eq_left h]
    exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
  simp only [dite_eq_right h]
  refine ContDiff.sum (fun j _ => ?_)
  exact ((eval_smooth (a j)).comp (u.toContinuousLinearEquiv.contDiff.comp contDiff_fst)).mul
    ((contDiff_apply ℝ ℝ j).comp contDiff_snd)

/-- Evaluating the recurrence along the solution gives a companion
system. Uniqueness against the zero solution makes its zero set invariant. -/
theorem Realizes.invariant (hr : Realizes F u X) {a : Fin (k+1) → P m}
    (ha : Relation X k a) (hγ : ODE.Solves F x γ) (hx : Zeros X k (u x))
    (t : ℝ) (ht : 0 ≤ t) : Zeros X k (u (γ t)) := by
  let G (z : E × Point (k+1)) := (F z.1, companion a (u z.1) z.2)
  have smooth : ContDiff ℝ 1 G := (hr.smooth.comp contDiff_fst).prodMk (companion_smooth u a)
  have h₁ : ODE.Solves G (x,0) (fun s => (γ s,stack X k (u (γ s)))) := by
    refine ⟨Prod.ext hγ.1 ?_,fun s hs => (hγ.2 s hs).prodMk ?_⟩
    · change stack X k (u (γ 0)) = 0
      rw [hγ.1]
      exact funext hx
    apply hasDerivWithinAt_pi.mpr
    intro i
    rw [step ha]
    exact hr.jet_deriv hγ _ _ hs
  have h₂ : ODE.Solves G (x,0) (fun s => (γ s,0)) := by
    refine ⟨Prod.ext hγ.1 rfl,fun s hs => (hγ.2 s hs).prodMk ?_⟩
    have hz : companion a (u (γ s)) 0 = 0 := by
      ext i
      simp [companion]
    rw [hz]
    exact hasDerivWithinAt_const _ _ _
  have heq : stack X k (u (γ t)) = 0 :=
    congrArg Prod.snd (h₁.unique h₂ smooth.locallyLipschitz ht)
  exact fun i => congrFun heq i

/-- A trajectory has constant energy exactly when the first finitely
many Lie derivatives vanish at its initial point. -/
theorem Realizes.constant_iff (hr : Realizes F u X) {a : Fin (k+1) → P m}
    (ha : Relation X k a) (hγ : ODE.Solves F x γ) :
    Zeros X k (u x) ↔ ∀ t : ℝ, 0 ≤ t →
      aeval (u (γ t)) (energy m) = aeval (u x) (energy m) := by
  constructor
  · intro hz
    let f (t : ℝ) := aeval (u (γ t)) (energy m)
    let b := aeval (u x) (energy m)
    have hs : ODE.Solves (0 : ℝ → ℝ) b f := by
      refine ⟨by simp [f,b,hγ.1],fun t ht => ?_⟩
      have hd := hr.jet_deriv hγ 0 t ht
      have h0 : aeval (u (γ t)) (jet X (0+1)) = 0 := hr.invariant ha hγ hz t ht 0
      rw [h0] at hd
      exact hd
    have hc : ODE.Solves (0 : ℝ → ℝ) b (fun _ => b) :=
      ⟨rfl,fun _ _ => hasDerivWithinAt_const _ _ _⟩
    have hl : ContDiff ℝ 1 (0 : ℝ → ℝ) := contDiff_const
    exact fun t ht => hs.unique hc hl.locallyLipschitz ht
  intro he
  have next_zero (j : ℕ) (c : ℝ)
      (h : ∀ t : ℝ, 0 ≤ t → aeval (u (γ t)) (jet X j) = c) (t : ℝ) (ht : 0 ≤ t) :
      aeval (u (γ t)) (jet X (j+1)) = 0 := by
    have hh : HasDerivWithinAt (fun s => aeval (u (γ s)) (jet X j)) 0 (Ici 0) t :=
      (hasDerivWithinAt_const _ _ c).congr (fun s hs => h s hs) (h t ht)
    exact ((hr.jet_deriv hγ j t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Ici 0 t ht))
  have hzero (j : ℕ) : ∀ t : ℝ, 0 ≤ t → aeval (u (γ t)) (jet X (j+1)) = 0 := by
    induction j with
    | zero => exact next_zero 0 _ he
    | succ j ih => exact next_zero (j+1) 0 ih
  intro i
  simpa only [hγ.1] using hzero i.val 0 le_rfl

@[simp] theorem eval_energy (w : Point m) :
    aeval w (energy m) = ∑ i, w i ^ 2 := by
  simp [energy]

theorem norm_le_energy (w : Point m) : ‖w‖ ^ 2 ≤ aeval w (energy m) := by
  rw [eval_energy]
  have h : ‖w‖ ≤ Real.sqrt (∑ i, w i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun i => w i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- These two predicates quantify only over reals and finite indices. -/
def Isolated (X : System m) (k : ℕ) :=
  ∃ b : ℝ, 0 < b ∧ ∀ w : Point m, aeval w (energy m) < b → Zeros X k w → w = 0

def Trivial (X : System m) (k : ℕ) := ∀ w : Point m, Zeros X k w → w = 0

theorem Realizes.criterion [ProperSpace E] (hr : Realizes F u X)
    (hb : Bound F (fun x => aeval (u x) (energy m))) {a : Fin (k+1) → P m}
    (ha : Relation X k a) :
    (ODE.LAS F ↔ Isolated X k) ∧ (ODE.GAS F ↔ Trivial X k) := by
  have hc : Continuous (fun x => aeval (u x) (energy m)) :=
    (eval_smooth _).continuous.comp u.continuous
  have hd (x : E) : ‖x‖ ^ 2 ≤ aeval (u x) (energy m) := by
    rw [← u.norm_map x]
    exact norm_le_energy _
  obtain ⟨hl,hg⟩ := hb.criterion hr.smooth.locallyLipschitz hc (by rw [eval_energy]; simp) hd
    (Z := fun x => Zeros X k (u x)) (fun _ _ hγ => hr.constant_iff ha hγ)
  rw [hl,hg]
  constructor
  · constructor
    · rintro ⟨b,hb,h⟩
      refine ⟨b,hb,fun w => ?_⟩
      obtain ⟨y,rfl⟩ := u.surjective w
      exact fun h₁ h₂ => by rw [h y h₁ h₂,map_zero]
    rintro ⟨b,hb,h⟩
    exact ⟨b,hb,fun y h₁ h₂ => u.map_eq_zero_iff.mp (h _ h₁ h₂)⟩
  constructor
  · intro h w
    obtain ⟨y,rfl⟩ := u.surjective w
    exact fun hy => by rw [h y hy,map_zero]
  exact fun h y hy => u.map_eq_zero_iff.mp (h _ hy)

end Stability.Endpoint
