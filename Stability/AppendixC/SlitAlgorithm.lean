import Stability.AppendixC.SlitSchedule
import Stability.AppendixC.SlitSearch
import Stability.AppendixC.SlitUpdate

/-! Parameterize a stage by its initial shift, the program, the jet
order and the stage number. One computable search works for all four. -/
namespace Stability.Slit.Interpolation
open Scalar.Numeric

abbrev Query := ℕ × ℕ × ℕ
def packed (i : ℕ) : Set ℕ := plan i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2

def packStage (i : Query) (n : ℕ) := Nat.pair i.1 (Nat.pair i.2.1 n)

theorem packed_eq (i : Query) (n : ℕ) :
    packed (packStage i n) = plan i.1 i.2.1 n := by simp [packed,packStage]

theorem packed_comp : ComputablePred (fun z : ℕ × ℕ => z.2 ∈ packed z.1) := by
  have h := Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have h' := Primrec.unpair.comp (Primrec.snd.comp h)
  exact (plan_pr.comp ((Primrec.fst.comp h).pair
    ((Primrec.fst.comp h').pair ((Primrec.snd.comp h').pair .snd)))).computablePred

theorem packStage_pr : Primrec₂ packStage :=
  (Primrec₂.natPair.comp (Primrec.fst.comp .fst)
    (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)).to₂

variable {σ : Type} [Primcodable σ]

theorem pull {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop}
    (hp : ComputablePred P) {f : α → β} (hf : Primrec f) :
    ComputablePred (fun x => P (f x)) := by
  classical
  exact Computable.computablePred (hp.decide.comp hf.to_comp)

set_option maxHeartbeats 900000 in
theorem algorithm (D : σ → ℕ →₀ ℚ) (onto : Function.Surjective D)
    (hI : ComputablePred (fun z : ℕ × ℕ × ℕ × σ =>
      Settled (packed z.1) cap z.2.1 z.2.2.1 (D z.2.2.2)))
    (hR : ComputablePred (fun z : ℕ × ℕ × ℕ × σ × σ =>
      Admits (packed z.1) z.2.1 z.2.2.1 (D z.2.2.2.1) (D z.2.2.2.2))) :
    ∃ P : Query → ℕ → σ, Computable₂ P ∧
      ∀ i : Query, (∀ m, |D (P i m) m| ≤ cap m) ∧ (∀ m ≤ i.2.2, D (P i m) m = 0) ∧
      ∀ j : ℕ, 0 < j → (laurent j (label j) (fun m => (D (P i m) m : ℂ)) = 0 ↔
        ∃ b : ℕ, 0 < b ∧ j = 2*b ∧ ¬Shift i.1 i.2.1 b) := by
  let I (i : Query) (n : ℕ) (s : σ) := Settled (packed (packStage i n)) cap i.2.2 n (D s)
  let R (i : Query) (n : ℕ) (s t : σ) := Admits (packed (packStage i (n+1))) i.2.2 n (D s) (D t)
  have hi : ComputablePred (fun z : Query × ℕ × σ => I z.1 z.2.1 z.2.2) :=
    pull hI (f := fun z : Query × ℕ × σ => (packStage z.1 z.2.1,z.1.2.2,z.2))
      ((packStage_pr.comp .fst (Primrec.fst.comp .snd)).pair
      ((Primrec.snd.comp (Primrec.snd.comp .fst)).pair .snd))
  have hr : ComputablePred (fun z : Query × ℕ × σ × σ => R z.1 z.2.1 z.2.2.1 z.2.2.2) :=
    pull hR (f := fun z : Query × ℕ × σ × σ => (packStage z.1 (z.2.1+1),z.1.2.2,z.2))
      ((packStage_pr.comp .fst (Primrec.succ.comp (Primrec.fst.comp .snd))).pair
      ((Primrec.snd.comp (Primrec.snd.comp .fst)).pair .snd))
  obtain ⟨s₀,hs₀⟩ := onto 0
  have h₀ (i : Query) : I i 0 s₀ := by
    unfold I
    rw [hs₀]
    exact ⟨fun m => by simpa using (cap_pos m).le,by simp,by simp,fun _ h h' => by omega⟩
  have ex : ∀ i n s, I i n s → ∃ t, R i n s t := by
    intro i n s hs
    simp only [I,R,packed_eq] at hs ⊢
    obtain ⟨Q,hQ⟩ := update (plan_mono i.1 i.2.1 (Nat.le_succ n))
      (plan_large _ _ _) hs
    obtain ⟨t,rfl⟩ := onto Q
    exact ⟨t,hQ⟩
  obtain ⟨P,hP,hS,hA⟩ := iterate_search s₀ I R hi hr h₀ ex (fun _ _ _ _ h => h.1)
  simp only [I,R,packed_eq] at hS hA
  refine ⟨P,hP,fun i => ?_⟩
  obtain ⟨hb,hk,he⟩ := limit (P := fun m => D (P i m)) (hS i) (hA i)
    (plan_mono i.1 i.2.1)
  refine ⟨hb,hk,fun j hj => ?_⟩
  exact not_iff_not.mp ((he _ hj).trans (plan_iff _ _ _))

end Stability.Slit.Interpolation
