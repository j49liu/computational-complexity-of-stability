import Stability.Section09.AffineRows

/-! # The two-input affine right-hand side in Lemma 9.2 -/
noncomputable section
namespace Stability.Reward.Arithmetic
open MvPolynomial
variable {ι J K : Type}

open Rates.Universal

open scoped Classical

abbrev Registers (J : Type) := Fin 2 ⊕ J

def attach (A B : K → Assignment (Registers J)) (c : Assignment K) :
    Template (Registers J) (K ⊕ Fin 2) :=
  ⟨Sum.elim A 0,Sum.elim B (fun i => Pi.single (Sum.inl i) 1),
    Sum.elim c ![0,-1],Sum.elim 0 ![1,0],Sum.elim 0 ![0,1]⟩

theorem attach_iff [Fintype J] (A B : K → Assignment (Registers J)) (c : Assignment K)
    (e n : ℤ) (x : Assignment (Registers J)) :
    (attach A B c).Solves e n x ↔
      (∀ i, evaluate (A i) (B i) x = c i) ∧ x (Sum.inl 0) = e ∧ x (Sum.inl 1) = n-1 := by
  classical
  have h (i : Fin 2) : evaluate 0 (Pi.single (Sum.inl i) 1) x = x (Sum.inl i) := by
    simp [evaluate,Pi.single_apply,ite_mul]
  rw [Template.Solves,Sum.forall]
  simp only [Template.rhs,attach,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,add_zero,h]
  rw [Fin.forall_fin_two]
  simp [sub_eq_add_neg,add_comm]

theorem System.affine {P : Assignment (Fin 2) → Prop} (hp : System P) :
    ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K) (T : Template J K),
      Nonempty J ∧ ∀ e n : ℤ, (∃ x, T.Solves e n x) ↔ P ![e,n-1] := by
  obtain ⟨J,K,iJ,iK,f,hf,h⟩ := hp
  choose A B c he using fun i => (hf i).expand
  refine ⟨Registers J,K ⊕ Fin 2,inferInstance,inferInstance,attach A B c,⟨Sum.inl 0⟩,fun e n => ?_⟩
  rw [h]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hr,h₀,h₁⟩ := (attach_iff _ _ _ _ _ _).mp hx
    have hx' : Sum.elim ![e,n-1] (x ∘ Sum.inr) = x := by
      funext i
      rcases i with i|i
      · fin_cases i
        · exact h₀.symm
        · exact h₁.symm
      · rfl
    refine ⟨x ∘ Sum.inr,fun i => ?_⟩
    rw [hx',he,hr,sub_self]
  · rintro ⟨x,hx⟩
    refine ⟨Sum.elim ![e,n-1] x,(attach_iff _ _ _ _ _ _).mpr ⟨?_,rfl,rfl⟩⟩
    intro i
    exact sub_eq_zero.mp ((he _ _).symm.trans (hx i))

theorem affine_index :
    ∃ (v r : ℕ) (T : Template (Fin v) (Fin r)),
      0 < v ∧ ∀ e j : ℕ, (∃ x, T.Solves e (j+1) x) ↔ U e j := by
  obtain ⟨P,hP,h⟩ := index_system
  obtain ⟨J,K,iJ,iK,T,hJ,hT⟩ := hP.affine
  let a := (Fintype.equivFin J).symm
  let b := (Fintype.equivFin K).symm
  refine ⟨_,_,T.reindex a b,Fintype.card_pos,fun e j => ?_⟩
  rw [T.reindex_exists,hT,add_sub_cancel_right,h]

end Stability.Reward.Arithmetic
