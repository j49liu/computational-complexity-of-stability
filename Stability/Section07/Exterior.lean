import Stability.Section07.ClearTests

/-! Noncancellation at large chart points. The exterior assumptions
are needed only on a half-space, even though separation works on
arbitrary disjoint closed sets. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

namespace Sensor
open Set

theorem outside (a L : ℝ) (p : Polynomial) {v : U} (h : readAt a v p ≠ 0) :
    ∃ u : U, L < u 0 ∧ readAt a u p ≠ 0 := by
  let r : ℚ →+* MvPolynomial (Fin 3) ℝ := MvPolynomial.C.comp (algebraMap ℚ ℝ)
  let vars (i : Option (Fin 3)) : MvPolynomial (Fin 3) ℝ :=
    i.elim (MvPolynomial.C a) MvPolynomial.X
  let H := MvPolynomial.eval₂Hom r vars
  have he (u : U) : MvPolynomial.eval u (H p) = readAt a u p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C c => simp [H,r,readAt]
    | add x y hx hy => simp only [map_add,hx,hy]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul]
      cases i <;> simp [H,vars,readAt]
  by_contra! hn
  have hz : H p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Ioi L) (fun _ => Set.Ioi_infinite L)
    intro u hu
    rw [he,hn u (hu 0 (Set.mem_univ _)),map_zero]
  exact h (by rw [← he,hz,map_zero])

structure Signs (D Y : Polynomial) (S Ψ : Test) : Prop where
  far : ∃ L : ℝ, ∀ a : ℝ, 0 < a → ∀ u : U, L < u 0 →
    test D Y S a u a < 0 ∧ 1 ≤ limit Ψ u

theorem Signs.top {D Y : Polynomial} {S Ψ : Test} (h : Signs D Y S Ψ)
    (J : ℕ) (p : Polynomial) {a : ℝ} (ha : 0 < a) {v : U} (hp : readAt a v p ≠ 0) :
    ∃ u, leading D Y S Ψ J a u * readAt a u p ≠ 0 := by
  obtain ⟨L,hl⟩ := h.far
  obtain ⟨u,hu,hn⟩ := outside a L p hp
  obtain ⟨hs,hψ⟩ := hl a ha u hu
  exact ⟨u,mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (factor_pos D Y a u ha).ne') hs.ne) (zero_lt_one.trans_le hψ).ne') hn⟩

theorem tests (D Y : Polynomial) (K F H G : Set (Index → ℝ))
    (hk : IsCompact K) (hf : IsClosed F) (hd : Disjoint K F)
    (hh : IsCompact H) (hg : IsClosed G) (he : Disjoint H G)
    (L : ℝ) (hl : ∀ a : ℝ, 0 < a → ∀ u : U, L < u 0 →
      pair u (sensor D Y a u a) ∈ F ∧ pair u 0 ∈ G) :
    ∃ S Ψ : Test, Signs D Y S Ψ ∧
      (∀ x ∈ K, 1 ≤ Separation.eval x S) ∧ (∀ x ∈ F, Separation.eval x S ≤ -1) ∧
      (∀ x ∈ H, Separation.eval x Ψ ≤ -1) ∧ (∀ x ∈ G, 1 ≤ Separation.eval x Ψ) := by
  obtain ⟨S,hk,hf⟩ := Separation.separate hk hf hd
  obtain ⟨P,hh,hg⟩ := Separation.separate hh hg he
  refine ⟨S,-P,⟨L,fun a ha u hu => ?_⟩,hk,hf,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hl a ha u hu
    exact ⟨(hf _ h₁).trans_lt (by norm_num),by rw [limit,map_neg]; linarith [hg _ h₂]⟩
  · rw [map_neg]; linarith [hh _ hx]
  rw [map_neg]; linarith [hg _ hx]

end Sensor
end Stability.Radial.Lift
