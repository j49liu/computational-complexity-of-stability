import Stability.AppendixA.TransferInversionMeasure
import Stability.AppendixA.TransferPorts

/-! # Inspection values along a completed guarded real path

Use the actual real stack values at the two visits. The starting
values need only pass the transfer guards and decode to the prescribed
input. There is no assumption that they encode any canonical tape. -/
namespace Stability.Transfer

variable {Q I A : Type} [DecidableEq I] {B : ℕ} {R η : ℝ}
    {f : Letter I A ≃ Stack.Letter B} {g : Graph Q I A}
    {q s t : State Q I} {x y : Bool → ℝ} {m n : ℕ}

/-- Cut a guarded path at its requested physical step. -/
theorem Ports.cut (h : Ports g f R η n q x t y) (hm : m ≤ n) :
    ∃ u z, Ports g f R η m q x u z ∧ Ports g f R η (n-m) u z t y := by
  induction m generalizing n q x with
  | zero => exact ⟨_,_,.nil,h⟩
  | succ m ih =>
    cases h with
    | nil => omega
    | cons e a h =>
      obtain ⟨u,z,hp,hs⟩ := ih h (Nat.le_of_succ_le_succ hm)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨u,z,.cons e a hp,hs⟩

/-- Every observation on the decoded path occurs at the same time on
the guarded path, and decodes to the same two infinite stacks. -/
theorem Ports.observe (hg : Branch g) (hR : R ≠ 0) (hη : η < 1/2)
    (h : Ports g f R η n q x t y) {z : Tape I A}
    (hp : Run g m q (fromPort f R η x) s z) (hm : m ≤ n) :
    ∃ w, Ports g f R η m q x s w ∧ fromPort f R η w = z ∧
      Ports g f R η (n-m) s w t y := by
  obtain ⟨u,w,hr,hs⟩ := h.cut hm
  obtain ⟨k,hk,hz⟩ := hp.after hg (hr.read hR hη) le_rfl
  obtain rfl : k = 0 := by omega
  cases hz
  exact ⟨w,hr,rfl,hs⟩

theorem Ports.observe_iff (hg : Branch g) (hR : R ≠ 0) (hη : η < 1/2)
    (h : Ports g f R η n q x t y) (ht : ∀ ⦃a r⦄, ¬Edge g t a r)
    (P : Tape I A → Prop) :
    (∃ w, Ports g f R η m q x s w ∧ P (fromPort f R η w)) ↔
      ∃ z, Run g m q (fromPort f R η x) s z ∧ P z := by
  constructor
  · rintro ⟨w,hw,hp⟩
    exact ⟨_,hw.read hR hη,hp⟩
  rintro ⟨z,hz,hp⟩
  have hm := (h.read hR hη).prefix_le hg ht hz
  obtain ⟨w,hw,he,_⟩ := h.observe hg hR hη hz hm
  exact ⟨w,hw,he.symm ▸ hp⟩

end Stability.Transfer

namespace Stability.Unary
open Transfer Counter.Print

variable {m : ℕ} {A B C H : Type} {K : ℕ} {c : Padding.Cost}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {k n x : ℕ} {R η : ℝ}
    {f : Letter (Option (Logical.Slot (Fin (m+1)))) (Option Unit ⊕ H) ≃ Stack.Letter k}
    {u v : Bool → ℝ}

theorem guarded_inspections (h : Interpreter a b d K c) (hR : R ≠ 0) (hη : η < 1/2)
    (hu : memory (fromPort f R η u) = start m H x)
    (hr : Ports (physical a b d) f R η n (.base (program a b d).start) u
      (.base (program a b d).stop) v) :
    let P := fun i => Ports (physical a b d) f R η i (.base (program a b d).start) u
    let D := fun w => measurement (fromPort f R η w)
    ∃ j l z z' i s, x = label j l z ∧
      memory (fromPort f R η v) = start m H (label j l z') ∧ 0 < i ∧ i < s ∧ s < n ∧
      (∀ r y, (∃ w, P r (.base first) w ∧ D w = y) ↔ r = i ∧ y = j) ∧
      (∀ r y, (∃ w, P r (.base second) w ∧ D w = y) ↔
        r = s ∧ y = j+Padding.clock c j l) := by
  have hc : Completes a b d n (fromPort f R η u) (fromPort f R η v) := hr.read hR hη
  obtain ⟨j,l,z,z',hx,hv,i,s,hi,hs,hn,ha,hb⟩ := hc.measures h hu
  have hg := compile_branch (program a b d).branch
  refine ⟨j,l,z,z',i,s,hx,hv,hi,hs,hn,fun r y => ?_,fun r y => ?_⟩
  · exact (hr.observe_iff hg hR hη (fun _ _ => terminal (program a b d))
      (fun t => measurement t = y)).trans (ha r y)
  exact (hr.observe_iff hg hR hη (fun _ _ => terminal (program a b d))
    (fun t => measurement t = y)).trans (hb r y)

/-- Sample and patch the same external tape as in a symbolic cycle.
Only the internal transfer routine uses guarded real coordinates. -/
def GuardedCycle (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (f : Letter (Option (Logical.Slot (Fin (m+1)))) (Option Unit ⊕ H) ≃ Stack.Letter k)
    (R η : ℝ) (p q : Boundary) (n : ℕ) : Prop :=
  ∃ u v z, memory (fromPort f R η u) = start m H (enter p) ∧
    Ports (physical a b d) f R η n (.base (program a b d).start) u
      (.base (program a b d).stop) v ∧
    memory (fromPort f R η v) = start m H (label q.1 q.2.1 z) ∧ q.2.2 = patch p.2.2 z

variable {p q : Boundary}

theorem GuardedCycle.read (hR : R ≠ 0) (hη : η < 1/2)
    (hr : GuardedCycle a b d f R η p q n) : Cycle a b d p q n := by
  obtain ⟨u,v,z,hu,hp,hv,hq⟩ := hr
  exact ⟨_,_,z,hu,hp.read hR hη,hv,hq⟩

theorem guarded_cycle_iff (hR : 1 < R) (hη : η < 1/2)
    (hm : ((k:ℝ)+1)/(R-1) ≤ η) :
    GuardedCycle a b d f R η p q n ↔ Cycle a b d p q n := by
  refine ⟨GuardedCycle.read (by linarith) hη,?_⟩
  rintro ⟨u,v,z,hu,hp,hv,hq⟩
  unfold Completes at hp
  refine ⟨coordinates f R u,coordinates f R v,z,?_,hp.ports f hR hm,?_,hq⟩
  · rwa [coordinate_left f hR hη hm]
  rwa [coordinate_left f hR hη hm]

theorem GuardedCycle.project (hR : R ≠ 0) (hη : η < 1/2)
    (hr : GuardedCycle a b d f R η p q n) :
    ∃ t ≤ n, Epoch (program a b d) p q t :=
  (hr.read hR hη).project (Run.splits _)

theorem Interpreter.guarded_cycle (h : Interpreter a b d K c) (hR : 1 < R)
    (hη : η < 1/2) (hm : ((k:ℝ)+1)/(R-1) ≤ η) (hp : Epoch (program a b d) p q n) :
    ∃ t, 0 < t ∧ t ≤ budget K (Padding.clock c p.1 p.2.1) ∧
      GuardedCycle a b d f R η p q t := by
  obtain ⟨t,ht,hb,hr⟩ := h.cycle hp
  exact ⟨t,ht,hb,(guarded_cycle_iff hR hη hm).mpr hr⟩

end Stability.Unary
