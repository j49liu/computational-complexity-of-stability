import Stability.AppendixA.WindowTicks
import Stability.AppendixA.WindowSelect
import Stability.AppendixA.WireAttach

/-! # Separating the window token from the unary header

The selector stores the residue in the finite control. Running the
corresponding increment circuit backwards removes precisely that many
ticks, leaving the multiple of 24 on the sheet. -/

noncomputable section
namespace Stability.WindowCode
open Wire Panel Unary

def strip (m : ℕ) (H : Type) : Fan (Track m) (Ink H) Token :=
  (selectToken m H).attach (fun t => (addTicks m H (number t).val).back)
    (fun _ => (add_silent _).back)

variable {m n : ℕ} {H : Type} {c : Core} {t : Token}

theorem strip_run (hn : join c t+1 < n) (l r : Outer m H) :
    ∃ w, w.length ≤ 80*(n+1) ∧
      (strip m H).Exec (sheet (join c t) n l r) w t (sheet (24*writeCode c) n l r) := by
  obtain ⟨a,ha,ea⟩ := select_run hn l r
  rw [part_join] at ea
  obtain ⟨b,hb,eb⟩ := add_run (x := 24*writeCode c) (k := (number t).val) hn l r
  refine ⟨_,?_,ea.attach (b := fun t => (addTicks m H (number t).val).back) eb.back
    (fun _ => (add_silent _).back)⟩
  have hk := hb.trans (Nat.mul_le_mul_right _ (show (number t).val ≤ 23 by omega))
  simp only [List.length_append,List.length_cons,undo,List.length_map,List.length_reverse]
  omega

theorem strip_forward {u v : Sheet m H} {w : Log m H}
    (h : (strip m H).Exec u w t v) :
    ∃ c n l r, join c t+1 < n ∧ u = sheet (join c t) n l r ∧
      v = sheet (24*writeCode c) n l r := by
  unfold strip at h
  obtain ⟨_,_,_,_,ea,_⟩ := h.detach
  obtain ⟨y,n,l,r,hn,rfl,rfl,_⟩ := select_forward ea
  have hy : join (body y) (part y)+1 < n := by rwa [join_parts]
  obtain ⟨_,_,hr⟩ := strip_run hy l r
  rw [join_parts] at hr
  exact ⟨_,_,_,_,hy,by rw [join_parts],(h.unique hr).2.2⟩

end Stability.WindowCode
