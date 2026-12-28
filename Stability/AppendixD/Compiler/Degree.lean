import Stability.AppendixD.Compiler.Layers
import Stability.Section10.FactorListsMap

/-!
# Detecting the exact degree after all cancellations

The low layers cannot cancel a nonzero homogeneous top layer. We check
this in the decoder's accumulated coefficients, so the argument also
applies to lists containing zero coefficients or repeated monomials.
-/
noncomputable section
namespace Stability.Isolation.Compiler
open Plane Pad Power Stability.Isolation.Geometry

def Below (d : ℕ) (F : State → State) : Prop :=
  ∃ l : Poly.Table 2, Poly.eval l = F ∧
    ∀ k, d ≤ degree k → Power.read (Poly.coeff l k) = 0

variable {d m e i : ℕ} {F G : State → State} {T : VectorFamily}

theorem Lists.below (h : Lists T) (hh : Homogeneous m (T e)) (hm : m < d) : Below d (T e) := by
  obtain ⟨l,_,hl⟩ := h
  have he : Poly.eval (l e) = T e := funext (hl e)
  refine ⟨l e,he,fun k hk => ?_⟩
  rw [← he] at hh
  exact by_contra fun hn => hm.not_ge ((Poly.homogeneous_coeff hh k hn) ▸ hk)

theorem Below.add (h : Below d F) (g : Below d G) : Below d (F + G) := by
  obtain ⟨l,rfl,hl⟩ := h
  obtain ⟨p,rfl,hp⟩ := g
  refine ⟨l++p,funext (Factor.append_eval l p),fun k hk => ?_⟩
  rw [Factor.append_coeff,hl k hk,hp k hk,add_zero]

theorem Below.exact (h : Below d F) (ht : Lists T) (hh : Homogeneous d (T e))
    (hne : ∃ x, T e x ≠ 0) (hd : 0 < d) (hi : Poly.field 2 i = F + T e) :
    Poly.ExactDegree d (Poly.decode 2 i) := by
  obtain ⟨l,hl,hlo⟩ := h
  obtain ⟨p,_,hp⟩ := ht
  have he : Poly.eval (Poly.decode 2 i) = Poly.eval (l ++ p e) := by
    change Poly.field 2 i = _
    rw [hi,← hl,← show Poly.eval (p e) = T e from funext (hp e)]
    exact (funext (Factor.append_eval _ _)).symm
  have hc (k) (hk : d ≤ degree k) :
      Power.read (Poly.coeff (Poly.decode 2 i) k) = Power.read (Poly.coeff (p e) k) := by
    rw [Poly.coeff_of_eval_eq he,Factor.append_coeff,hlo k hk,zero_add]
  have ht' : Poly.field 2 (Poly.encode (p e)) = T e := by
    rw [Poly.field,Poly.decode_encode]
    exact funext (hp e)
  rw [← ht'] at hh hne
  have ht'' := (Poly.homogeneous_domain hd hh hne).2
  rw [Poly.decode_encode] at ht''
  obtain ⟨k,hk,hn⟩ := ht''.2
  exact ⟨fun j hj => (hc j hj.le).trans (ht''.1 j hj),k,hk,
    fun hz => hn ((hc k hk.ge).symm.trans hz)⟩

theorem zero_jet_of_shift {k : ℕ} (h : Lists T)
    (hF : ∀ x, F x = X x^k • T e x) (hz : T e 0 = 0) : Gaussian.ZeroJet k F := by
  rw [funext hF]
  exact Pulses.Word.Common.vanishing_power (by unfold X Z W; fun_prop) (h.smooth e) X_zero hz k

end Stability.Isolation.Compiler
