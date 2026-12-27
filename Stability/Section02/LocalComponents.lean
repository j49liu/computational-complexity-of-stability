import Stability.Section02.LocalIndex
import Stability.Section02.LocalTails

/-! # Strict componentwise Taylor programs

All radii here are arbitrary positive rationals. At a multi-index the
answer is the tuple of rational coefficients. One cutoff suffices for
the finitely many components. Both translations preserve that table
and the represented field on the original open cube. -/
noncomputable section
namespace Stability.StrictTaylor
open Plane Pad Power Euler LocalTaylor
variable {n e : ℕ} {A : Multi n → Space n} {F : Space n → Space n}

structure Name (p : Program n) (e : ℕ) (A : Multi n → Space n)
    (F : Space n → Space n) : Prop where
  represents : ∀ x, ‖x‖ < radius e → HasSum (fun k => monomial x k • A k) (F x)
  get : ∀ k, ∃ v, p.coeff e.unpair.2 k v
  exactCoeff : ∀ k v, p.coeff e.unpair.2 k v → Power.read v = A k
  stop : ∀ u, rat u < radius e → ∀ j, ∃ m, p.cutoff e.unpair.2 u j m
  tail : ∀ u, rat u < radius e → ∀ j m, p.cutoff e.unpair.2 u j m →
    StrictTail A (rat u) j m

structure EntireName (p : Program n) (e : ℕ) (A : Multi n → Space n)
    (F : Space n → Space n) : Prop where
  represents : ∀ x, HasSum (fun k => monomial x k • A k) (F x)
  get : ∀ k, ∃ v, p.coeff e k v
  exactCoeff : ∀ k v, p.coeff e k v → Power.read v = A k
  stop : ∀ u j, ∃ m, p.cutoff e u j m
  tail : ∀ u j m, p.cutoff e u j m → StrictTail A (rat u) j m

def Accepts (e : ℕ) (F : Space n → Space n) :=
  F 0 = 0 ∧ ∃ A, Name (decoder n) e A F

def Entire (e : ℕ) (F : Space n → Space n) :=
  F 0 = 0 ∧ ∃ A, EntireName (decoder n) e A F

variable {q : ℕ → ℕ}

/-- A vector cutoff from the componentwise routine at the translated radius. -/
def collect (p : Program n) (hq : Primrec q) : Program n where
  coeff := p.coeff
  cutoff e u d N := ∃ m, p.cutoff e (q u) (d+(n+2)) m ∧ m+1 = N
  coeff_re := p.coeff_re
  cutoff_re := by
    apply enum_exists
    have hp := Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)
    have hu := Primrec.fst.comp (Primrec.snd.comp hp)
    have hd := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
    have hn := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp))
    have h := pre p.cutoff_re ((Primrec.fst.comp hp).pair ((hq.comp hu).pair
      ((Primrec.nat_add.comp hd (.const (n+2))).pair .snd)))
    exact both h (Primrec.eq.comp (Primrec.succ.comp .snd) hn).computablePred.to_re

/-- A strict componentwise cutoff from the vector routine. -/
def separate (p : Program n) (hq : Primrec q) : Program n where
  coeff := p.coeff
  cutoff e u j m := p.cutoff e (q u) (j+1) m
  coeff_re := p.coeff_re
  cutoff_re := by
    have he := Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ)
    have h := pre p.cutoff_re (he.pair ((hq.comp (Primrec.fst.comp .snd)).pair
      ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp .snd))).pair
        (Primrec.snd.comp (Primrec.snd.comp .snd)))))
    exact h

theorem to_local (n : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ e (F : Space n → Space n), Accepts e F → LocalTaylor.Accepts (f e) F := by
  obtain ⟨f,hf,hi⟩ := LocalTaylor.index (collect (decoder n) Primrec.id)
  refine ⟨f,hf,fun e F h => ?_⟩
  obtain ⟨A,hA⟩ := h.2
  refine ⟨h.1,A,hi _ _ _ ⟨hA.represents,hA.get,hA.exactCoeff,?_,?_⟩⟩
  · intro u hu d _
    obtain ⟨m,hm⟩ := hA.stop u hu (d+(n+2))
    exact ⟨_,m,hm,rfl⟩
  rintro u hu d _ _ ⟨m,hm,rfl⟩
  exact (hA.tail u hu _ _ hm).vector (rat_pos _).le

theorem from_local (n : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ e (F : Space n → Space n), LocalTaylor.Accepts e F → Accepts (f e) F := by
  obtain ⟨f,hf,hi⟩ := graph_index (separate (decoder n) Primrec.id)
  refine ⟨f,hf,fun e F h => ?_⟩
  obtain ⟨A,hA⟩ := h.2
  obtain ⟨hr,hc,ht⟩ := hi e
  refine ⟨h.1,A,⟨by simpa only [hr] using hA.represents,
    by simpa only [hc,separate] using hA.get,by simpa only [hc,separate] using hA.exactCoeff,?_,?_⟩⟩
  · intro u hu j
    rw [hr] at hu
    obtain ⟨m,hm,_⟩ := hA.component_cutoff hu j
    exact ⟨m,(ht _ _ _).mpr hm⟩
  intro u hu j m hm
  rw [hr] at hu
  obtain ⟨_,_,hb⟩ := hA.component_cutoff hu j
  exact hb m ((ht _ _ _).mp hm)

private def above (R : ℕ) := Nat.pair R 0
private theorem above_pr : Primrec above := Primrec₂.natPair.comp .id (.const 0)
private def larger (u : ℕ) := u.unpair.1 + 1
private theorem larger_pr : Primrec larger := Primrec.succ.comp (Primrec.fst.comp .unpair)

theorem to_entire (n : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ e (F : Space n → Space n), Entire e F → Power.Accepts (f e) F := by
  obtain ⟨f,hf,hi⟩ := Power.index (collect (decoder n) above_pr)
  refine ⟨f,hf,fun e F h => ?_⟩
  obtain ⟨A,hA⟩ := h.2
  refine ⟨h.1,A,hi _ _ _ ⟨hA.represents,hA.get,hA.exactCoeff,?_,?_⟩⟩
  · intro R d _
    obtain ⟨m,hm⟩ := hA.stop (above R) (d+(n+2))
    exact ⟨_,m,hm,rfl⟩
  rintro R d _ _ ⟨m,hm,rfl⟩
  have hr : (R:ℝ) ≤ rat (above R) := by simp [above,rat]
  exact ((hA.tail _ _ _ hm).vector (rat_pos _).le).down (by positivity) hr

theorem from_entire (n : ℕ) : ∃ f : ℕ → ℕ, Primrec f ∧
    ∀ e (F : Space n → Space n), Power.Accepts e F → Entire (f e) F := by
  obtain ⟨f,hf,hi⟩ := graph_index (separate (decoder n) larger_pr)
  refine ⟨fun e => (f (Nat.pair 0 e)).unpair.2,Primrec.snd.comp (Primrec.unpair.comp
    (hf.comp (Primrec₂.natPair.comp (.const 0) .id))),fun e F h => ?_⟩
  obtain ⟨A,hA⟩ := h.2
  obtain ⟨_,hc,ht⟩ := hi (Nat.pair 0 e)
  simp only [Nat.unpair_pair,separate] at hc ht
  refine ⟨h.1,A,hA.represents,by simpa only [hc] using hA.get,
    by simpa only [hc] using hA.exactCoeff,?_,?_⟩
  · intro u j
    obtain ⟨m,hm⟩ := hA.stop (larger u) (j+1) (by omega)
    exact ⟨m,(ht _ _ _).mpr hm⟩
  intro u j m hm
  have hb : Tail A (larger u) (j+1) m :=
    hA.tail (larger u) _ (by omega) _ ((ht _ _ _).mp hm)
  have hr : rat u ≤ (larger u:ℝ) := by
    simp only [rat,larger,Nat.cast_add,Nat.cast_one]
    exact div_le_self (by positivity) (by simp)
  exact (hb.down (rat_pos _).le hr).strict (rat_pos _).le

end Stability.StrictTaylor
