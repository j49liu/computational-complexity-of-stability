import Stability.AppendixA.CountdownLabels

/-! Each valid input can complete the epoch at every sufficiently
large capacity. The same two exterior streams survive every epoch. -/
namespace Stability.Countdown
open Unary Wire Panel


open Rates.Universal
variable {d : Devices} {u v z : Sheet d.m d.H} {w a : Log d.m d.H} {h g : Header}

theorem one (d : Devices) (hh : Good h) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ l r : Outer d.m d.H, ∃ w, Wire.Epoch (graph d)
      (sheet (writeCode h) n l r) w (sheet (writeCode (pred h)) n l r) := by
  obtain ⟨t,ht⟩ := d.showIndex h hh
  obtain ⟨k,hk⟩ := d.decrement h hh
  refine ⟨writeCode h+2+t+(5*h.1+6)+k,fun n hn l r => ?_⟩
  obtain ⟨_,_,hs⟩ := Reader.replay (x := writeCode h) (n := n) (by omega) l r
  obtain ⟨_,_,he⟩ := Panel.replay ht (n := n) (by omega) l r false
  obtain ⟨_,_,ha⟩ := Panel.replace hk (n := n) (by omega) l r
  exact ⟨_,epoch_iff.mpr (hs.seq (he.seq ha none) none)⟩

inductive Run (d : Devices) :
    Sheet d.m d.H → List (Log d.m d.H) → Sheet d.m d.H → Prop
  | nil {u : _} : Run d u [] u
  | cons {u v z : _} {w : _} {L} : Wire.Epoch (graph d) u w v → Run d v L z → Run d u (w::L) z

def tape (d : Devices) (j n t c N : ℕ) (l r : Outer d.m d.H) :=
  sheet (writeCode ((j,n,t,c) : Header)) N l r

variable {j n t c : ℕ}

theorem common (d : Devices) (hs : Seen j n t) (hc : c ≤ n) :
    ∃ B, ∀ N ≥ B, ∀ l r : Outer d.m d.H, ∃ L, L.length = c ∧
      Run d (tape d j n t c N l r) L (tape d j n t 0 N l r) := by
  induction c with
  | zero => exact ⟨0,fun _ _ _ _ => ⟨[],rfl,.nil⟩⟩
  | succ c ih =>
    obtain ⟨B,hB⟩ := ih (by omega)
    obtain ⟨K,hK⟩ := one (h := (j,n,t,c+1)) d ⟨Nat.succ_pos _,hc,hs⟩
    refine ⟨max B K,fun N hN l r => ?_⟩
    obtain ⟨w,hw⟩ := hK N (max_le_iff.mp hN).2 l r
    obtain ⟨L,hL,he⟩ := hB N (max_le_iff.mp hN).1 l r
    exact ⟨w::L,by rw [List.length_cons,hL],.cons hw he⟩

theorem consecutive (d : Devices) (h : U j n) :
    ∃ t B, ∀ N ≥ B, ∀ l r : Outer d.m d.H, ∃ L, L.length = n+1 ∧
      Run d (tape d j (n+1) t (n+1) N l r) L (tape d j (n+1) t 0 N l r) := by
  obtain ⟨t,ht⟩ := (seen_iff j (n+1)).mpr h
  exact ⟨t,common d ht le_rfl⟩


end Stability.Countdown
