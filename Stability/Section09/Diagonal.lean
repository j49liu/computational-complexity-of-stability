import Stability.Section03.Rows

/-! # Finite systems of diagonal quadratic equations

The relation may have auxiliary integer variables. Pulling back a
system by a variable map allows repeated inputs. Conjunction and
existential quantification keep the auxiliary set finite. -/
noncomputable section
namespace Stability.Reward.Arithmetic
open MvPolynomial
variable {ι J K : Type}

abbrev Assignment (ι : Type) := ι → ℤ

inductive Diagonal : (Assignment ι → ℤ) → Prop where
  | constant (a : ℤ) : Diagonal (fun _ => a)
  | input (i : ι) : Diagonal (fun x => x i)
  | square (i : ι) : Diagonal (fun x => x i ^ 2)
  | add {f g} (hf : Diagonal f) (hg : Diagonal g) : Diagonal (fun x => f x + g x)
  | sub {f g} (hf : Diagonal f) (hg : Diagonal g) : Diagonal (fun x => f x - g x)

theorem Diagonal.rename {f : Assignment ι → ℤ} (h : Diagonal f) (u : ι → J) :
    Diagonal (fun x => f (x ∘ u)) := by
  induction h with
  | constant a => exact .constant a
  | input i => exact .input (u i)
  | square i => exact .square (u i)
  | add _ _ hf hg => exact hf.add hg
  | sub _ _ hf hg => exact hf.sub hg

def System (P : Assignment ι → Prop) : Prop :=
  ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K)
    (f : K → Assignment (ι ⊕ J) → ℤ), (∀ i, Diagonal (f i)) ∧
    ∀ x, P x ↔ ∃ y, ∀ i, f i (Sum.elim x y) = 0

namespace System
variable {P Q : Assignment ι → Prop}

theorem congr (h : System P) (he : ∀ x, P x ↔ Q x) : System Q := by
  rw [← show P = Q from funext fun x => propext (he x)]
  exact h

theorem equation {f g : Assignment ι → ℤ} (hf : Diagonal f) (hg : Diagonal g) :
    System (fun x => f x = g x) := by
  refine ⟨Empty,Unit,inferInstance,inferInstance,
    fun _ x => f (x ∘ Sum.inl) - g (x ∘ Sum.inl),
    fun _ => (hf.sub hg).rename Sum.inl,fun x => ?_⟩
  constructor
  · exact fun h => ⟨0,fun _ => sub_eq_zero.mpr h⟩
  · exact fun ⟨_,h⟩ => sub_eq_zero.mp (h ())

theorem both (hp : System P) (hq : System Q) : System (fun x => P x ∧ Q x) := by
  obtain ⟨A,B,iA,iB,f,hf,hp⟩ := hp
  obtain ⟨C,D,iC,iD,g,hg,hq⟩ := hq
  let l : ι ⊕ A → ι ⊕ (A ⊕ C) := Sum.map id Sum.inl
  let r : ι ⊕ C → ι ⊕ (A ⊕ C) := Sum.map id Sum.inr
  let H : B ⊕ D → Assignment (ι ⊕ (A ⊕ C)) → ℤ :=
    Sum.elim (fun i z => f i (z ∘ l)) (fun i z => g i (z ∘ r))
  have hl (x : Assignment ι) (y : Assignment (A ⊕ C)) :
      Sum.elim x y ∘ l = Sum.elim x (y ∘ Sum.inl) := by funext i; cases i <;> rfl
  have hr (x : Assignment ι) (y : Assignment (A ⊕ C)) :
      Sum.elim x y ∘ r = Sum.elim x (y ∘ Sum.inr) := by funext i; cases i <;> rfl
  refine ⟨A ⊕ C,B ⊕ D,inferInstance,inferInstance,H,?_,fun x => ?_⟩
  · rintro (i|i)
    · exact (hf i).rename l
    · exact (hg i).rename r
  simp only [hp,hq,Sum.forall,H,Sum.elim_inl,Sum.elim_inr,hl,hr]
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    exact ⟨Sum.elim u v,hu,hv⟩
  · rintro ⟨y,hu,hv⟩
    exact ⟨⟨y ∘ Sum.inl,hu⟩,y ∘ Sum.inr,hv⟩

theorem eliminate [Fintype J] {P : Assignment (ι ⊕ J) → Prop} (hp : System P) :
    System (fun x : Assignment ι => ∃ y : Assignment J, P (Sum.elim x y)) := by
  obtain ⟨A,B,iA,iB,f,hf,h⟩ := hp
  let l := Equiv.sumAssoc ι J A
  refine ⟨J ⊕ A,B,inferInstance,iB,fun i z => f i (z ∘ l),fun i => (hf i).rename l,fun x => ?_⟩
  have he (w : Assignment (J ⊕ A)) :
      Sum.elim x w ∘ l = Sum.elim (Sum.elim x (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    funext i
    rcases i with (i|i)|i <;> rfl
  simp only [h,he]
  constructor
  · exact fun ⟨y,z,hz⟩ => ⟨Sum.elim y z,hz⟩
  · exact fun ⟨w,hw⟩ => ⟨w ∘ Sum.inl,w ∘ Sum.inr,hw⟩

end System

end Stability.Reward.Arithmetic
