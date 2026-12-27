import Stability.AppendixA.UnaryVisits

/-! # Successful executions and their costs at arbitrary inputs -/
namespace Stability.Unary
open Logical Counter.Print

variable {m K : ℕ} {p : Printer} {c : Padding.Cost} {A B C H : Type}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}

theorem Ready.complete (h : Ready a b d K p c) {x t : ℕ} {z : Memory m H}
    (hr : (program a b d).Executes t (start m H x) z) :
    ∃ j n u v, x = label j n u ∧ z = start m H (label j n v) ∧
      Ordered.forward (p j n) u = some v ∧
      Visits a b d x (label j n v) j (Padding.clock c j n) t ∧
      t ≤ (2*K+6)*(Padding.clock c j n+1) := by
  obtain ⟨_,_,hw⟩ := hr.first
  obtain ⟨_,_,hw'⟩ := hw.first
  obtain ⟨k,y,hy⟩ := hw'.first
  obtain ⟨q,hq⟩ := h.1 _ _ _ hy
  obtain ⟨j,n,u,v,rfl,rfl,hf⟩ := dispatch_iff.mp hq
  obtain ⟨t',ht',hv⟩ := (h.2 j n u v hf).visits
  obtain ⟨rfl,rfl⟩ := Run.unique_end (program a b d).branch (program a b d).last hr hv.executes
  exact ⟨j,n,u,v,rfl,rfl,hf,hv,ht'⟩

theorem Ready.accepts (h : Ready a b d K p c) (j n : ℕ) (u v : Ordered.Data) :
    (∃ t, (program a b d).Executes t (start m H (label j n u)) (start m H (label j n v))) ↔
      Ordered.forward (p j n) u = some v := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨j',n',u',v',hx,hy,hf,_⟩ := h.complete ht
    have he : ((j,n,u) : Job) = (j',n',u') := write_inj hx
    obtain ⟨rfl,rfl,rfl⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
    have hh := congrArg (fun s : Memory m H => (s.1 (.bank false 0)).length) hy
    simp only [start,initial,pack,data,ports,input,word,unary] at hh
    have hh' : label j n v = label j n v' := by simpa using hh
    have hv : ((j,n,v) : Job) = (j,n,v') := write_inj hh'
    rw [(Prod.mk.inj (Prod.mk.inj hv).2).2]
    exact hf
  intro hf
  have hr : Stages a b d K (Padding.clock c j n) j (label j n u) (label j n v) :=
    h.2 j n u v hf
  obtain ⟨t,_,hv⟩ := Stages.visits hr
  exact ⟨t,hv.executes⟩

def space (m K : ℕ) := Fintype.card (Slot (Fin (m+1))) + (2*K+6)

theorem Ready.prefix (h : Ready a b d K p c) {j n : ℕ} {u v : Ordered.Data}
    (he : Ordered.forward (p j n) u = some v) {t q z}
    (hr : Run (program a b d).edge t (program a b d).start (start m H (label j n u)) q z) :
    t ≤ (2*K+6)*(Padding.clock c j n+1) ∧
      cells z ≤ space m K * (Padding.clock c j n+1) := by
  have hst := h.2 _ _ _ _ he
  obtain ⟨r,hb,hv⟩ := hst.visits
  have ht := (Run.prefix_le (program a b d).branch (program a b d).last hv.executes hr).trans hb
  have hs := (start_cells m H (label j n u)).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hst.1))
  exact ⟨ht,hr.space.trans (by rw [space,add_mul];exact Nat.add_le_add hs ht)⟩

end Stability.Unary
