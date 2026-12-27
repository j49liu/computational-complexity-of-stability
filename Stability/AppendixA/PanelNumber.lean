import Stability.AppendixA.PanelFresh

/-! Number the physical alphabet bijectively. Both sentinel values
are fixed before any tape is chosen. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


variable {m b : ℕ} {H : Type}

theorem number (m : ℕ) (H : Type) [Fintype H] :
    ∃ b : ℕ, ∃ f : Symbol m H ≃ Stack.Letter b, Numbered f := by
  classical
  let p : Symbol m H := .col gap
  let q : Symbol m H := .col mark
  have hqp : q ≠ p := fun he => (distinct (m := m) (H := H)).2.2.1 (Letter.col.inj he)
  let b := size (Track m) (Ink H)
  let e : Symbol m H ≃ Stack.Letter b := Transfer.number _ _
  have h : e q ≠ e p := e.injective.ne hqp
  have hb : 1 < b+1 := by
    have h' := Fin.val_ne_of_ne h
    omega
  let a : Stack.Letter b := ⟨0,Nat.succ_pos _⟩
  let c : Stack.Letter b := ⟨1,hb⟩
  let g := e.trans (Equiv.swap (e p) a)
  have hg : g p = a := Equiv.swap_apply_left ..
  have hn : a ≠ g q := hg ▸ g.injective.ne hqp.symm
  let f := g.trans (Equiv.swap (g q) c)
  have hp : f p = a := by
    change Equiv.swap (g q) c (g p) = a
    rw [hg,Equiv.swap_apply_of_ne_of_ne hn (by simp [a,c])]
  have hq : f q = c := Equiv.swap_apply_left ..
  refine ⟨b,f,?_,?_⟩
  · change (f p).val+1 = 1
    rw [hp]
  change (f q).val+1 = 2
  rw [hq]


end Stability.Panel
