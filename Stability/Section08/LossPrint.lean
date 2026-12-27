import Stability.Section08.FlipPrint

/-! # Printing the scalar equation in the even-degree construction

The second input supplies a scalar polynomial in the original variables.
Its first output coordinate becomes the new scalar velocity. The other
coordinates are supplied by the scalar multiplier construction. -/
noncomputable section
namespace Stability.Uniform
open Plane Pad Power Euler Scalar Numeric

variable {n d i k : ℕ}

private def lossVector (v : VectorCode n) : VectorCode (n+1) :=
  ((Poly.zeroVec n).1,Fin.cases (Net.unpack v.1).1 (fun _ => natQ 0))

private def lossTerm (p : Multi n × VectorCode n) :=
  (Padding.expo p.1,lossVector p.2)

private theorem lossTerm_pr (n : ℕ) : Primrec (lossTerm (n := n)) := by
  refine (Primrec.fst.comp (Padding.term_pr n)).pair ((Primrec.const _).pair (tuple_pr ?_))
  intro j
  cases j using Fin.cases with
  | zero =>
    exact Primrec.fst.comp (Net.unpack_pr.comp (Primrec.fst.comp .snd))
  | succ j => exact .const _

def lossIndex (n i k : ℕ) :=
  Poly.encode (Poly.decode (n+1) (flipIndex n i) ++ (Poly.decode n k).map lossTerm)

theorem lossIndex_pr (n : ℕ) : Primrec₂ (lossIndex n) := by
  have hm : Primrec (fun l : Poly.Table n => l.map lossTerm) :=
    Primrec.list_map (g := fun _ p => lossTerm p) .id ((lossTerm_pr n).comp .snd).to₂
  exact ((Poly.encode_pr _).comp (Primrec.list_append.comp
    ((Poly.decode_pr _).comp ((flipIndex_pr n).comp .fst))
    (hm.comp ((Poly.decode_pr n).comp .snd)))).to₂

private theorem split_lossVector (v : VectorCode n) :
    flipSplit n (Power.read (lossVector v)) = (0,(Power.read v).1 0) := by
  refine Prod.ext (Prod.ext ?_ (funext fun j => ?_)) rfl
  · have h := congrArg Prod.fst (Poly.read_zero (n := n))
    exact h
  · change val ((lossVector v).2 j.succ) = 0
    simp [lossVector]

private theorem split_lossMap (l : Poly.Table n) (x : Space (n+1)) :
    flipSplit n (Poly.eval (l.map lossTerm) x) =
      (0,(Poly.eval l (flipSplit n x).1).1 0) := by
  change _ = (0,(Poly.eval l (Padding.split n x).1).1 0)
  induction l with
  | nil => simp [Poly.eval]; rfl
  | cons p l ih =>
    simp only [Poly.eval,List.map_cons,List.sum_cons,lossTerm,map_add,map_smul,
      Padding.expo_monomial,split_lossVector] at ih ⊢
    rw [ih]
    apply Prod.ext <;> simp

theorem loss_formula (n i k : ℕ) (x : Space (n+1)) :
    flipSplit n (Poly.field (n+1) (lossIndex n i k) x) =
      ((flipSplit n x).2 • Poly.field n i (flipSplit n x).1,
        (Poly.field n k (flipSplit n x).1).1 0) := by
  have happ (s t : Poly.Table (n+1)) :
      Poly.eval (s ++ t) x = Poly.eval s x + Poly.eval t x := by simp [Poly.eval]
  rw [Poly.field,lossIndex,Poly.decode_encode,happ,map_add,split_lossMap]
  have hv := flip_formula n i x
  rw [Poly.field] at hv
  rw [hv]
  apply Prod.ext <;> simp [Poly.field]

theorem loss_homogeneous (h : Homogeneous d (Poly.field n i))
    (hk : ∀ (c : ℝ) x, (Poly.field n k (c • x)).1 0 = c^(d+1) * (Poly.field n k x).1 0) :
    Homogeneous (d+1) (Poly.field (n+1) (lossIndex n i k)) := by
  intro c x
  apply (flipSplit n).injective
  rw [map_smul,loss_formula,loss_formula,map_smul]
  apply Prod.ext
  · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h c,smul_smul,pow_succ]
    congr 1
    ring
  · exact hk c _

theorem loss_print {n d : ℕ} (hd : 0 < d) :
    ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧ ∀ i k, Poly.Domain n d i → Homogeneous d (Poly.field n i) →
      (∀ (c : ℝ) x, (Poly.field n k (c • x)).1 0 = c^(d+1) * (Poly.field n k x).1 0) →
      Poly.Domain (n+1) (d+1) (g i k) ∧ Homogeneous (d+1) (Poly.field (n+1) (g i k)) ∧
      (ODE.LS (Poly.field (n+1) (g i k)) ↔ ODE.LS
        (fun p : Space n × ℝ => (p.2 • Poly.field n i p.1,(Poly.field n k p.1).1 0))) := by
  refine ⟨lossIndex n,lossIndex_pr n,fun i k hi h hk => ⟨?_,loss_homogeneous h hk,?_⟩⟩
  · apply Poly.homogeneous_domain (Nat.lt_succ_of_le hd.le) (loss_homogeneous h hk)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (Poly.nonzero hi)
    refine ⟨(flipSplit n).symm (x,1),fun he => hx ?_⟩
    have hz := congrArg (flipSplit n) he
    rw [loss_formula,ContinuousLinearEquiv.apply_symm_apply,map_zero,one_smul] at hz
    exact congrArg Prod.fst hz
  · exact (Moments.coordinates
      (g := fun p : Space n × ℝ => (p.2 • Poly.field n i p.1,(Poly.field n k p.1).1 0))
      (flipSplit n) (loss_formula n i k)).1

end Stability.Uniform

