import Stability.AppendixA.TransferProjection
import Stability.AppendixA.TransferEpoch

/-! # From complete physical runs to logical runs -/
noncomputable section
namespace Stability.Transfer
variable {I A H Q : Type} [DecidableEq I]

def Splits (g : Graph Q I A) :=
  ∀ ⦃n q x t y⦄, Run g n (.base q) x (.base t) y →
    (q = t ∧ x = y) ∨
    ∃ r c z k, k < n ∧ g q c r ∧ Physical c x z ∧ Run g k (.base r) z (.base t) y

theorem reverse_run {g : Logical.Graph Q I A H} {read : Media I A H → Rows I A H}
    (hs : Splits (compile g)) (hf : Faithful read)
    {n : ℕ} {q t : Q} {x y : Media I A H}
    (h : Run (compile g) n (.base q) x (.base t) y) :
    ∃ j ≤ n, Logical.Run g j q (project (read x)) t (project (read y)) := by
  induction n using Nat.strong_induction_on generalizing q x with
  | h n ih =>
    rcases hs h with ⟨rfl,rfl⟩|⟨r,_,z,k,hk,⟨c,he,rfl⟩,ha,hr⟩
    · exact ⟨0,Nat.zero_le _,.nil⟩
    obtain ⟨m,hm,h'⟩ := ih k hk hr
    exact ⟨m+1,by omega,.cons he (hf.acts ha) h'⟩

end Stability.Transfer

namespace Stability.Unary
open Transfer Logical Counter.Print

abbrev Medium (m : ℕ) (H : Type) := Media (Slot (Fin (m+1))) (Option Unit) H

variable {m K : ℕ} {A B C H : Type} {c : Padding.Cost}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {read : Medium m H → Rows (Slot (Fin (m+1))) (Option Unit) H}

def Completes (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (i : ℕ) (u v : Medium m H) :=
  Transfer.Run (physical a b d) i (.base (program a b d).start) u (.base (program a b d).stop) v

theorem Completes.sound (hs : Splits (physical a b d)) (hf : Faithful read)
    (h : Interpreter a b d K c) {i : ℕ} {u v : Medium m H} {x : ℕ}
    (hu : project (read u) = start m H x) (hr : Completes a b d i u v) :
    ∃ j n z z' t, t ≤ i ∧ x = label j n z ∧ project (read v) = start m H (label j n z') ∧
      Visits a b d x (label j n z') j (Padding.clock c j n) t ∧ t ≤ K*(Padding.clock c j n+1) := by
  obtain ⟨t,ht,hr⟩ := reverse_run hs hf hr
  rw [hu] at hr
  obtain ⟨j,n,z,z',hx,he,hv,hb,_⟩ := h.complete _ _ _ hr
  exact ⟨j,n,z,z',t,ht,hx,he,hv,hb⟩

end Stability.Unary
