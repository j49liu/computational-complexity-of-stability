import Stability.AppendixB.Reduction
import Stability.Section02.Tests

/-!
# Coding rows in the five-dimensional oscillator

A sparse pairing code replaces the dyadic partition. The stage is the
pair of an element of the row and its first accepting time. Nesting the
row label twice gives the estimate (row n - 1)^4 < n used at resonance.
-/

noncomputable section
namespace Stability.Five
open Plane Scalar Rates Rates.Universal Scalar.Machine Encodable

def row (n : ℕ) := (n-1).unpair.1.unpair.1 + 1

def slot (j s : ℕ) := Nat.pair (Nat.pair j 0) s + 1

def event (e j s : ℕ) := Resonance.active e (Nat.pair (Nat.pair j s.unpair.1) s.unpair.2)

def active (k e n : ℕ) := k < n ∧ (n-1).unpair.1.unpair.2 = 0 ∧
  event e (n-1).unpair.1.unpair.1 (n-1).unpair.2

instance decide (k e : ℕ) : DecidablePred (active k e) := by
  intro n
  unfold active event
  infer_instance

theorem row_pr : Primrec row :=
  Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp
    (Primrec.unpair.comp (Primrec.nat_sub.comp .id (.const 1))))))

theorem active_pr (k : ℕ) : PrimrecRel (active k) := by
  have a : Primrec (fun n : ℕ => (n-1).unpair) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp .id (.const 1))
  have b := Primrec.unpair.comp (Primrec.fst.comp a)
  have c := Primrec.unpair.comp (Primrec.snd.comp a)
  exact PrimrecPred.and (Primrec.nat_lt.comp (.const k) .snd)
    (PrimrecPred.and (Primrec.eq.comp ((Primrec.snd.comp b).comp .snd) (.const 0))
      (Resonance.active_primrec.comp .fst ((Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (Primrec.fst.comp b) (Primrec.fst.comp c))
        (Primrec.snd.comp c)).comp .snd)))

theorem active_pos {k e n} (h : active k e n) : k < n := h.1

theorem row_pos (n : ℕ) : 0 < row n := Nat.succ_pos _

theorem row_le {n : ℕ} (h : 0 < n) : row n ≤ n := by
  unfold row
  have := Nat.unpair_left_le (n-1)
  have := Nat.unpair_left_le (n-1).unpair.1
  omega

private theorem sq_left (n : ℕ) : n.unpair.1 ^ 2 ≤ n := by
  suffices ∀ a b, a ^ 2 ≤ Nat.pair a b by simpa using this n.unpair.1 n.unpair.2
  intro a b
  rw [Nat.pair]
  split <;> nlinarith

theorem row_bound {n : ℕ} (h : 0 < n) : (row n - 1)^4 < n := by
  have hu := Nat.pow_le_pow_left (sq_left (n-1).unpair.1) 2
  have ht := hu.trans (sq_left (n-1))
  rw [← pow_mul] at ht
  exact lt_of_le_of_lt ht (by omega)

@[simp] theorem row_slot (j s : ℕ) : row (slot j s) = j+1 := by
  simp [slot,row]

@[simp] theorem active_slot (k e j s : ℕ) :
    active k e (slot j s) ↔ k < slot j s ∧ event e j s := by
  simp [active,slot]

theorem event_finite (e j : ℕ) :
    {s | event e j s}.Finite ↔ {a | U e (Nat.pair j a)}.Finite := by
  let label := fun s : ℕ => s.unpair.1
  have ev (s : ℕ) : event e j s ↔
      First (encodeInstance (program e) (encode (data e,Nat.pair j s.unpair.1))) s.unpair.2 := by
    simp [event,Resonance.active]
  have he : label '' {s | event e j s} = {a | U e (Nat.pair j a)} := by
    ext a
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact (halts_iff_first _).mpr ⟨_,(ev s).mp hs⟩
    · intro ha
      obtain ⟨t,ht⟩ := (halts_iff_first _).mp ha
      exact ⟨Nat.pair a t,(ev _).mpr (by simpa using ht),by simp [label]⟩
  rw [← he]
  refine ⟨fun h => h.image _,fun h => Set.Finite.of_finite_image h ?_⟩
  intro s hs t ht hst
  have hu := (ev s).mp hs
  change s.unpair.1 = t.unpair.1 at hst
  rw [hst] at hu
  have hh := first_unique hu ((ev t).mp ht)
  simpa using congrArg (fun u : ℕ × ℕ => Nat.pair u.1 u.2)
    (show s.unpair = t.unpair from Prod.ext hst hh)

theorem finite_fiber (k e j : ℕ) :
    {n | active k e n ∧ row n = j+1}.Finite ↔ {a | U e (Nat.pair j a)}.Finite := by
  rw [← event_finite]
  constructor
  · intro h
    apply ((h.image fun n : ℕ => (n-1).unpair.2).union (Set.finite_Iic k)).subset
    intro s hs
    by_cases hk : k < slot j s
    · exact .inl ⟨slot j s,⟨(active_slot _ _ _ _).mpr ⟨hk,hs⟩,row_slot _ _⟩,by simp [slot]⟩
    · right
      change s ≤ k
      have hle : s ≤ slot j s - 1 := by
        simpa [slot] using Nat.unpair_right_le (Nat.pair (Nat.pair j 0) s)
      omega
  · intro h
    apply (h.image (slot j)).subset
    rintro n ⟨⟨hn,ha,he⟩,hr⟩
    have hj : (n-1).unpair.1.unpair.1 = j := Nat.succ.inj hr
    subst j
    refine ⟨_,he,?_⟩
    unfold slot
    rw [← ha,Nat.pair_unpair,Nat.pair_unpair]
    omega

theorem rows (k e : ℕ) : FiniteRows e ↔
    ∀ j, {n | active k e n ∧ row n = j+1}.Finite :=
  forall_congr' fun j => (finite_fiber k e j).symm

end Stability.Five
