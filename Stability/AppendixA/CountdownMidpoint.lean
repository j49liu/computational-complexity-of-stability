import Stability.AppendixA.CountdownTheorem
import Stability.AppendixA.WireMidpoint

/-! A finite countdown from one success midpoint to another. Inserting
one idle step in each trace preserves the inspected digits, the complete
header determined by the labels, and the number of complete epochs. -/
namespace Stability.Countdown.Midpoint
open Unary Wire Panel Rates.Universal

def graph (d : Devices) : Circuit d.m d.H := splitAtSuccess (Countdown.graph d)

theorem inspection (d : Devices) : Located (graph d) false :=
  (Countdown.inspection d).splitAtSuccess

theorem only (d : Devices) : Avoids (graph d) true :=
  (Countdown.only d).splitAtSuccess

def Record (d : Devices) (u : Sheet d.m d.H) (w : Log d.m d.H)
    (v : Sheet d.m d.H) (h : Header) :=
  ∃ a, w = fromMidpoint a ∧ Countdown.Record d u a v h

inductive Run (d : Devices) :
    Sheet d.m d.H → List (Log d.m d.H) → Sheet d.m d.H → Prop
  | nil {u : _} : Run d u [] u
  | cons {u v z : _} {w : _} {L} : Wire.Epoch (graph d) u w v → Run d v L z → Run d u (w::L) z

variable {d : Devices} {u v z x y : Sheet d.m d.H} {w a : Log d.m d.H} {h g : Header}
  {L : List (Log d.m d.H)}

@[simp] theorem record_fromMidpoint :
    Record d u (fromMidpoint w) v h ↔ Countdown.Record d u w v h := by
  simp [Record,fromMidpoint]

theorem forward (e : Wire.Epoch (graph d) u w v) : ∃ h, Record d u w v h := by
  obtain ⟨a,rfl,he⟩ := split_epoch.mp e
  obtain ⟨h,hr⟩ := Countdown.forward he
  exact ⟨h,a,rfl,hr⟩

theorem Record.good (e : Record d u w v h) : Good h := by
  obtain ⟨_,_,he⟩ := e
  exact he.1

theorem Record.source (e : Record d u w v h) : Entry d u h := by
  obtain ⟨_,_,he⟩ := e
  exact he.source

theorem Record.target (e : Record d u w v h) : Entry d v (pred h) := by
  obtain ⟨_,_,he⟩ := e
  exact he.target

theorem Record.member (e : Record d u w v h) : U h.1 (h.2.1-1) := by
  obtain ⟨_,_,he⟩ := e
  exact he.member

private theorem prepend {j : ℕ} (ha : Shown false j a) :
    Shown false j (fromMidpoint a) :=
  ha.before (w := [pause none]) (by simp [Quiet,pause])

theorem Record.shown (e : Record d u w v h) : Shown false h.1 w := by
  obtain ⟨_,rfl,he⟩ := e
  exact prepend he.2.1

theorem Record.pins (e : Record d u w v h) (f : Record d x a y g)
    {s t : List (Transfer.Move (Track d.m) (Ink d.H))}
    (he : labels w ++ s = labels a ++ t) : h = g := by
  obtain ⟨_,rfl,hw⟩ := e
  obtain ⟨_,rfl,ha⟩ := f
  exact hw.pins ha (List.cons.inj he).2

theorem determines (e : Record d u w v h) (f : Record d x a y g)
    (he : labels w = labels a) : h = g :=
  e.pins f (s := []) (t := []) (by rw [he])

theorem Run.lift (e : Countdown.Run d u L v) : Run d u (L.map fromMidpoint) v := by
  induction e with
  | nil => exact .nil
  | cons h _ ih => exact .cons (split_epoch_fromMidpoint.mpr h) ih

theorem Run.lower (e : Run d u L v) :
    ∃ K, L = K.map fromMidpoint ∧ Countdown.Run d u K v := by
  induction e with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons h _ ih =>
    obtain ⟨w,rfl,hw⟩ := split_epoch.mp h
    obtain ⟨K,rfl,e⟩ := ih
    exact ⟨w::K,rfl,.cons hw e⟩

@[simp] theorem run_map :
    Run d u (L.map fromMidpoint) v ↔ Countdown.Run d u L v := by
  refine ⟨fun e => ?_,Run.lift⟩
  obtain ⟨K,hK,h⟩ := e.lower
  have hi : Function.Injective (fromMidpoint (I := Track d.m) (A := Ink d.H)) :=
    fun _ _ e => (List.cons.inj e).2
  obtain rfl := List.map_injective_iff.mpr hi hK
  exact h

theorem Run.count (r : Run d u L v) (e : Entry d u h) : L.length ≤ h.2.2.2 := by
  obtain ⟨K,rfl,hr⟩ := r.lower
  rw [List.length_map]
  exact (hr.count e).1

theorem Record.extends (e : Record d u w v h) (r : Run d x L y) (ha : a ∈ L)
    (hlabels : labels a = labels w) :
    L.length ≤ h.2.1 ∧ ∀ c ∈ L, Shown false h.1 c := by
  obtain ⟨_,rfl,he⟩ := e
  obtain ⟨K,rfl,hr⟩ := r.lower
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨hb,hs⟩ := he.extends hr ha' (List.cons.inj hlabels).2
  refine ⟨by rwa [List.length_map],?_⟩
  intro c hc
  obtain ⟨_,hg,rfl⟩ := List.mem_map.mp hc
  exact prepend (hs _ hg)

/-- A particular complete epoch fixes the header even when a larger
finite segment has a different realization of the surrounding tape. -/
theorem Run.bound (r : Run d u L v) (hw : w ∈ L) :
    ∃ x y h, Record d x w y h ∧ L.length ≤ h.2.1 ∧ ∀ a ∈ L, Shown false h.1 a := by
  have he : ∃ x y, Wire.Epoch (graph d) x w y := by
    induction r with
    | nil => cases hw
    | cons h _ ih =>
      rcases List.mem_cons.mp hw with rfl|h'
      · exact ⟨_,_,h⟩
      exact ih h'
  obtain ⟨x,y,h⟩ := he
  obtain ⟨g,hg⟩ := forward h
  exact ⟨x,y,g,hg,hg.extends r hw rfl⟩

theorem terminal (e : Entry d u h) (hz : h.2.2.2 = 0) :
    ¬Wire.Epoch (graph d) u w v := by
  intro k
  obtain ⟨_,_,he⟩ := split_epoch.mp k
  exact Countdown.terminal e hz he

variable {j n t c : ℕ}

theorem common (d : Devices) (hs : Seen j n t) (hc : c ≤ n) :
    ∃ B, ∀ N ≥ B, ∀ l r : Outer d.m d.H, ∃ L, L.length = c ∧
      Run d (tape d j n t c N l r) L (tape d j n t 0 N l r) := by
  obtain ⟨B,hB⟩ := Countdown.common d hs hc
  refine ⟨B,fun N hN l r => ?_⟩
  obtain ⟨L,he,hr⟩ := hB N hN l r
  exact ⟨_,(List.length_map ..).trans he,Run.lift hr⟩

theorem consecutive (d : Devices) (h : U j n) :
    ∃ t B, ∀ N ≥ B, ∀ l r : Outer d.m d.H, ∃ L, L.length = n+1 ∧
      Run d (tape d j (n+1) t (n+1) N l r) L (tape d j (n+1) t 0 N l r) := by
  obtain ⟨t,ht⟩ := (seen_iff j (n+1)).mpr h
  exact ⟨t,common d ht le_rfl⟩

end Stability.Countdown.Midpoint
