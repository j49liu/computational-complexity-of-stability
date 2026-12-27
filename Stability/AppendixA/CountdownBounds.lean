import Stability.AppendixA.CountdownReplay

/-! The header determined by one complete epoch bounds every finite
run containing the same transfer labels, on either side of that epoch. -/
namespace Stability.Countdown
open Unary Wire Panel


open Rates.Universal
variable {d : Devices} {u v z : Sheet d.m d.H} {w a : Log d.m d.H} {h g : Header}

variable {L : List (Log d.m d.H)}

def Stamp (d : Devices) (h : Header) (w : Log d.m d.H) :=
  ∃ u v g, Record d u w v g ∧ g.1 = h.1 ∧ g.2.1 = h.2.1 ∧ g.2.2.1 = h.2.2.1

theorem Run.count (r : Run d u L v) (e : Entry d u h) :
    L.length ≤ h.2.2.2 ∧ ∀ w ∈ L, Stamp d h w := by
  induction r generalizing h with
  | nil => exact ⟨Nat.zero_le _,by simp⟩
  | @cons u y z w L hi _ ih =>
    obtain ⟨g,hg⟩ := forward hi
    obtain rfl := e.unique hg.source
    obtain ⟨hle,hst⟩ := ih hg.target
    constructor
    · have hh := hg.1.1
      change L.length ≤ _ - 1 at hle
      rw [List.length_cons]
      omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨_,_,_,hg,rfl,rfl,rfl⟩
    exact hst _ h

theorem Run.bound (r : Run d u L v) (hw : w ∈ L) :
    ∃ h, Good h ∧ L.length ≤ h.2.1 ∧ Stamp d h w ∧ ∀ a ∈ L, Shown false h.1 a := by
  have he : ∃ h, Entry d u h ∧ Good h := by
    cases r with
    | nil => simp at hw
    | cons h _ =>
      obtain ⟨g,hg⟩ := forward h
      exact ⟨g,hg.source,hg.1⟩
  obtain ⟨h,hh,hg⟩ := he
  obtain ⟨hle,hs⟩ := r.count hh
  refine ⟨h,hg,hle.trans hg.2.1,hs w hw,?_⟩
  intro a ha
  obtain ⟨_,_,_,he,hj,_⟩ := hs a ha
  exact hj ▸ he.2.1

theorem Record.extends (e : Record d u w v h)
    {x y : Sheet d.m d.H} (r : Run d x L y) (ha : a ∈ L) (hlabels : labels a = labels w) :
    L.length ≤ h.2.1 ∧ ∀ c ∈ L, Shown false h.1 c := by
  obtain ⟨s,_,hs,⟨_,_,g,hg,hj,hn,_⟩,he⟩ := r.bound ha
  obtain rfl := determines hg e hlabels
  exact ⟨hn.symm ▸ hs,hj.symm ▸ he⟩

theorem Record.member (e : Record d u w v h) : U h.1 (h.2.1-1) :=
  (seen_iff ..).mp ⟨_,e.1.2.2⟩

theorem terminal (he : Entry d u h) (hz : h.2.2.2 = 0) :
    ¬Wire.Epoch (graph d) u w v := by
  intro h'
  obtain ⟨_,he'⟩ := forward h'
  obtain rfl := he.unique he'.source
  exact (Nat.one_le_iff_ne_zero.mp he'.1.1) hz


end Stability.Countdown

