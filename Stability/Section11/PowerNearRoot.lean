import Stability.Section11.PowerCompare
import Stability.Section11.AverageBoxes

/-! A sign formula for a uniform residual tolerance on the unit interval.
The tolerance may depend on the coefficients and the desired accuracy. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology

open QE (Env Row DNF atom ind mul neg holds)
open Average.Words (power power_spec)
variable {m : ℕ}

def monic (c : Fin m → ℝ) (x : ℝ) := x^m + ∑ i, c i * x ^ i.val

def Nearby (p : ℝ → ℝ) (δ ε : ℝ) :=
  ∀ x, |x| < 1 → |p x| < ε → ∃ y, |y-x| < δ ∧ p y = 0

theorem tolerance {p : ℝ → ℝ} (hp : Continuous p) {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ b ∧ Nearby p δ ε := by
  let S := {x : ℝ | ∃ y, |y-x| < δ ∧ p y = 0}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,he⟩
    have hc : Continuous (fun t => |y-t|) := (continuous_const.sub continuous_id).abs
    exact (hc.continuousAt.eventually (gt_mem_nhds hy)).mono (fun t ht => ⟨y,ht,he⟩)
  let K := Icc (-1:ℝ) 1 ∩ Sᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right ho.isClosed_compl
  have hx (x : ℝ) (h : |x| < 1) (hn : x ∉ S) : x ∈ K := ⟨abs_le.mp h.le,hn⟩
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn h hp.abs.continuousOn
    have hpz : p z ≠ 0 := fun he => hz.2 ⟨z,by simpa using hd,he⟩
    refine ⟨min b |p z|,lt_min hb (abs_pos.mpr hpz),min_le_left _ _,fun x h₁ h₂ => ?_⟩
    change x ∈ S
    exact by_contradiction fun hn =>
      (hmin (hx x h₁ hn)).not_gt (lt_min_iff.mp h₂).2
  exact ⟨b,hb,le_rfl,fun x h₁ _ => by_contradiction fun hn => h ⟨x,hx x h₁ hn⟩⟩

def rowAt (m j : ℕ) : Row :=
  power (ind j) m ++ (Finset.univ : Finset (Fin m)).toList.flatMap fun i =>
    mul (ind (4+i.val)) (power (ind j) i.val)

def closeTo (a b : Row) := QE.meet (atom (b ++ a) 1) (atom (b ++ neg a) 1)

def rootFormula (m : ℕ) : DNF :=
  QE.universal 2
    (QE.opposite (QE.meet (closeTo (ind 2) QE.one) (closeTo (rowAt m 2) (ind 0))) ++
      QE.project 3 (QE.meet (closeTo (ind 3 ++ neg (ind 2)) (ind 1)) (atom (rowAt m 3) 0)))

def coeffs (m : ℕ) (τ : Env) : Fin m → ℝ := fun i => τ (4+i.val)

theorem rowAt_spec (m j : ℕ) (τ : Env) :
    QE.read τ (rowAt m j) = monic (coeffs m τ) (τ j) := by
  have he {α : Type} (l : List α) (f : α → Row) :
      QE.read τ (l.flatMap f) = (l.map fun i => QE.read τ (f i)).sum := by
    induction l with
    | nil => simp [QE.read_nil]
    | cons i l ih => simp [ih]
  rw [rowAt,QE.read_add,he,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  simp only [QE.read_mul,power_spec,QE.read_ind,monic,coeffs]

theorem closeTo_spec (a b : Row) (τ : Env) :
    holds τ (closeTo a b) ↔ |QE.read τ a| < QE.read τ b := by
  rw [closeTo,QE.holds_meet,QE.holds_atom,QE.holds_atom,QE.sign_pos,QE.sign_pos,
    QE.read_add,QE.read_add,QE.read_neg,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem coeffs_update (m : ℕ) (τ : Env) (j : ℕ) (hj : j < 4) (x : ℝ) :
    coeffs m (Function.update τ j x) = coeffs m τ := by
  funext i
  exact Function.update_of_ne (by omega : 4 + i.val ≠ j) _ _

theorem rootFormula_spec (m : ℕ) (τ : Env) :
    holds τ (rootFormula m) ↔ Nearby (monic (coeffs m τ)) (τ 1) (τ 0) := by
  simp only [rootFormula,QE.holds_universal,QE.holds_union,QE.holds_opposite,QE.holds_meet,
    closeTo_spec,QE.read_one,QE.read_ind,QE.holds_project,QE.read_add,QE.read_neg,QE.holds_atom,
    QE.sign_zero,rowAt_spec,coeffs_update _ _ 2 (by decide),coeffs_update _ _ 3 (by decide),
    Function.update_self,Function.update_of_ne (by decide : (2:ℕ) ≠ 3),
    Function.update_of_ne (by decide : (1:ℕ) ≠ 3),Function.update_of_ne (by decide : (1:ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0:ℕ) ≠ 2),← sub_eq_add_neg]
  unfold Nearby
  apply forall_congr'
  intro x
  exact imp_iff_not_or.symm.trans and_imp

end Stability.PowerBound
