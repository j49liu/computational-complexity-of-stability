import Stability.AppendixA.CountdownDevices
import Stability.AppendixA.PanelReplay
import Stability.AppendixA.WireSuccess

/-! A complete countdown epoch. The validation scan takes place
before the logical checks, and the success edge follows the decrement. -/
namespace Stability.Countdown
open Unary Wire Panel


def graph (d : Devices) : Circuit d.m d.H :=
  (Reader.check d.m d.H).seq ((display d.a false).seq (machine d.d) none) none

theorem inspection (d : Devices) : Located (graph d) false :=
  (Reader.silent.avoids _).located ((located d.a _).seq ((silent_machine d.d).avoids _))

theorem only (d : Devices) : Avoids (graph d) true :=
  (Reader.silent.avoids _).seq ((avoids d.a (by decide)).seq
    ((silent_machine d.d).avoids _) (by simp)) (by simp)

def Entry (d : Devices) (u : Sheet d.m d.H) (h : Header) :=
  ∃ n l r, writeCode h + 1 < n ∧ u = sheet (writeCode h) n l r

def Record (d : Devices) (u : Sheet d.m d.H) (w : Log d.m d.H)
    (v : Sheet d.m d.H) (h : Header) :=
  Good h ∧ Shown false h.1 w ∧ ∃ k l r a,
    let n := writeCode h + (k+1) + 1
    u = sheet (writeCode h) n l r ∧ v = sheet (writeCode (pred h)) n l r ∧
    writeCode (pred h)+1 < n ∧ w = Reader.record (writeCode h) k ++ a

variable {d : Devices} {u v z : Sheet d.m d.H} {w a : Log d.m d.H} {h g : Header}

theorem forward (hp : Wire.Epoch (graph d) u w v) : ∃ h, Record d u w v h := by
  rw [epoch_iff,graph] at hp
  obtain ⟨s,t,u',rfl,hs,ht⟩ := hp.cut
  obtain ⟨x,k,l,r,rfl,rfl,rfl⟩ := Reader.forward hs
  obtain ⟨a,b,y,rfl,ha,hb⟩ := ht.cut
  have hn : x+1 < x+(k+1)+1 := by omega
  obtain ⟨rfl,i,z,hz,hs'⟩ := projects ha hn
  obtain ⟨h,rfl,hh⟩ := d.valid _ _ _ hz
  obtain ⟨_,he⟩ := d.showIndex h hh
  have hshow := hs' h.1 (Logical.Run.unique_end d.a.branch d.a.last hz he).2
  obtain ⟨_,hd⟩ := d.decrement h hh
  obtain ⟨rfl,hk,hq⟩ := Panel.update hb hn hd
  have he' := hshow.after ((quiet_cons (pause none) b).mpr ⟨rfl,hq⟩)
  have he'' := he'.before (w := [pause none]) (by simp [Quiet,pause])
  exact ⟨h,hh,he''.before (Reader.silent.quiet hs),k,l,r,_,rfl,rfl,hk,rfl⟩

theorem Record.source (e : Record d u w v h) : Entry d u h := by
  obtain ⟨_,_,k,l,r,a,he,_,_,_⟩ := e
  exact ⟨_,l,r,by omega,he⟩

theorem Record.target (e : Record d u w v h) : Entry d v (pred h) := by
  obtain ⟨_,_,k,l,r,a,_,he,hn,_⟩ := e
  exact ⟨_,l,r,hn,he⟩

theorem Entry.unique (e : Entry d u h) (f : Entry d u g) : h = g := by
  obtain ⟨_,_,_,hn,rfl⟩ := e
  obtain ⟨_,_,_,hk,he⟩ := f
  exact write_inj (sheet_unique hn hk he).1


end Stability.Countdown

