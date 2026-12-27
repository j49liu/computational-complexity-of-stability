import Stability.Section02.LineSeries

/-! # Taylor programs on the real line

The coefficient query has a single natural exponent and a single
rational answer. Both versions of the cutoff use strict infinite tails
and positive rational radii. The local radius precedes the program
pair as in the higher-dimensional decoder. -/
noncomputable section
namespace Stability.Line
open Plane Pad Power Euler Rates.Universal Scalar.Numeric LocalTaylor

def coefficient (e a : ℕ) (v : QCode) := U e.unpair.1 (Encodable.encode (a,v))

def cutoff (e : ℕ) := (decoder 0).cutoff e

structure LocalName (e : ℕ) (A : ℕ → ℝ) (F : ℝ → ℝ) : Prop where
  represents : ∀ x, ‖x‖ < radius e → HasSum (fun k => x^k * A k) (F x)
  get : ∀ k, ∃ v, coefficient e.unpair.2 k v
  exactCoeff : ∀ k v, coefficient e.unpair.2 k v → val v = A k
  stop : ∀ u, rat u < radius e → ∀ j, ∃ m, cutoff e.unpair.2 u j m
  tail : ∀ u, rat u < radius e → ∀ j m, cutoff e.unpair.2 u j m → Tail A (rat u) j m

structure EntireName (e : ℕ) (A : ℕ → ℝ) (F : ℝ → ℝ) : Prop where
  represents : ∀ x, HasSum (fun k => x^k * A k) (F x)
  get : ∀ k, ∃ v, coefficient e k v
  exactCoeff : ∀ k v, coefficient e k v → val v = A k
  stop : ∀ u j, ∃ m, cutoff e u j m
  tail : ∀ u j m, cutoff e u j m → Tail A (rat u) j m

def Local (e : ℕ) (F : ℝ → ℝ) := F 0 = 0 ∧ ∃ A, LocalName e A F
def Entire (e : ℕ) (F : ℝ → ℝ) := F 0 = 0 ∧ ∃ A, EntireName e A F

private def entry (i : Fin 2) (k : Multi 0) (v : QCode) :=
  if k = axis i (degree k) then v else natQ 0

private def code (k : Multi 0) (v : QCode) : VectorCode 0 :=
  (Encodable.encode (entry 0 k v,entry 1 k v),fun _ => natQ 0)

private theorem code_read {A : ℕ → ℝ} {k : Multi 0} {v : QCode} (h : val v = A (degree k)) :
    Power.read (code k v) = coeff A k := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp only [Power.read,code,Fin.zero_eta,Fin.mk_one,Net.pt_zero,Net.pt_one,
      Net.unpack_encode,entry,coeff,pair,apply_ite val,h,nat_val,Nat.cast_zero]
  exact Subsingleton.elim _ _

private theorem axis_pr (i : Fin 2) : Primrec (axis i) := by
  fin_cases i
  · exact (Primrec.id.pair (.const 0)).pair (.const 0)
  exact ((Primrec.const 0).pair .id).pair (.const 0)

private theorem entry_pr (i : Fin 2) : Primrec₂ (entry i) :=
  (Primrec.ite (Primrec.eq.comp .fst
    ((axis_pr i).comp ((degree_pr 0).comp .fst))) .snd (.const _)).to₂

private theorem code_pr : Primrec₂ code :=
  ((Primrec.encode.comp (((entry_pr 0).comp .fst .snd).pair
    ((entry_pr 1).comp .fst .snd))).pair (.const _)).to₂

set_option maxHeartbeats 500000 in
def program : Program 0 where
  coeff e k u := ∃ v, coefficient e (degree k) v ∧ code k v = u
  cutoff := cutoff
  coeff_re := by
    apply enum_exists
    have ho := Primrec.fst (α := ℕ × Multi 0 × VectorCode 0) (β := QCode)
    have he := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp ho))
    have hk := Primrec.fst.comp (Primrec.snd.comp ho)
    have hu := Primrec.snd.comp (Primrec.snd.comp ho)
    have h := pre (P := fun z : ℕ × ℕ => U z.1 z.2) enumerable
      (he.pair (Primrec.encode.comp (((degree_pr 0).comp hk).pair .snd)))
    exact both h (Primrec.eq.comp (code_pr.comp hk .snd) hu).computablePred.to_re
  cutoff_re := (decoder 0).cutoff_re

variable {e : ℕ} {A : ℕ → ℝ} {F : ℝ → ℝ}

theorem LocalName.expand (h : LocalName e A F) :
    StrictTaylor.Name program e (coeff A) (field F) := by
  refine ⟨fun x hx => series x (fun i => h.represents _ ((norm_select x i).trans_lt hx)),
    ?_,?_,h.stop,fun u hu j m hm => (h.tail _ hu _ _ hm).pair⟩
  · intro k
    obtain ⟨v,hv⟩ := h.get (degree k)
    exact ⟨_,v,hv,rfl⟩
  rintro k _ ⟨v,hv,rfl⟩
  exact code_read (h.exactCoeff _ _ hv)

theorem EntireName.expand (h : EntireName e A F) :
    StrictTaylor.EntireName program e (coeff A) (field F) := by
  refine ⟨fun x => series x (fun _ => h.represents _),
    ?_,?_,h.stop,fun u j m hm => (h.tail _ _ _ hm).pair⟩
  · intro k
    obtain ⟨v,hv⟩ := h.get (degree k)
    exact ⟨_,v,hv,rfl⟩
  rintro k _ ⟨v,hv,rfl⟩
  exact code_read (h.exactCoeff _ _ hv)

end Stability.Line
