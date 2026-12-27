import Stability.Section07.UnsignedCuts

/-! # Phase advance between recorded returns

Positivity at each integer level prevents a later crossing of the same
level. The derivative may change sign between levels. -/

namespace Stability.Homogeneous
open Set
open Stability.Radial.Lift.Transport (earlier)

private theorem above {θ g : ℝ → ℝ} {x y z : ℝ}
    (hd : ∀ s ∈ Icc x y, HasDerivAt θ (g s) s)
    (hp : ∀ s ∈ Icc x y, θ s = z → 0 < g s) (hx : θ x = z) (hxy : x < y) :
    z < θ y := by
  have hbar {s} (hs : s ∈ Icc x y) : z ≤ θ s := by
    apply neg_le_neg_iff.mp
    exact image_le_of_deriv_right_lt_deriv_boundary (a := x) (b := y)
      (f := fun t => -θ t) (f' := fun t => -g t) (B := fun _ => -z) (B' := fun _ => 0)
      (fun t ht => (hd t ht).neg.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
      (neg_le_neg hx.ge) (fun _ => hasDerivAt_const _ _)
      (fun t ht he => neg_neg_of_pos (hp t (Ico_subset_Icc_self ht) (neg_inj.mp he))) hs
  have hy := right_mem_Icc.mpr hxy.le
  refine lt_of_le_of_ne (hbar hy) fun he => ?_
  obtain ⟨s,hs,hlt⟩ := earlier (hd y hy) (hp y hy he.symm) hxy
  exact hlt.not_ge (he.ge.trans (hbar (Ioo_subset_Icc_self hs)))

theorem phase_progress {θ g : ℝ → ℝ} {a b w : ℝ} {M : ℕ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt θ (g s) s) (hw : 0 < w)
    (hp : ∀ s ∈ Icc a b, (∃ k : ℤ, θ s = (k:ℝ)*w) → 0 < g s)
    (t : Fin (M+1) → ℝ) (ht : StrictMono t)
    (hh : ∀ i, t i ∈ Icc a b ∧ ∃ k : ℤ, θ (t i) = (k:ℝ)*w)
    (ha : t 0 = a) (hb : t (Fin.last M) = b) : (M:ℝ)*w ≤ θ b - θ a := by
  have step (i : Fin M) : θ (t i.castSucc) + w ≤ θ (t i.succ) := by
    obtain ⟨hx,k,hk⟩ := hh i.castSucc
    obtain ⟨hy,l,hl⟩ := hh i.succ
    have hs : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have h := above (fun s h => hd s (hs h)) (fun s h he => hp s (hs h) ⟨k,he⟩)
      hk (ht Fin.castSucc_lt_succ)
    rw [hl,mul_lt_mul_iff_left₀ hw] at h
    have he : k < l := by exact_mod_cast h
    have hf : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (show k+1 ≤ l by omega)
    rw [hk,hl]
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hf hw.le
  have lower (i : Fin (M+1)) : (i.val:ℝ)*w ≤ θ (t i) - θ a := by
    induction i using Fin.induction with
    | zero => simp [ha]
    | succ i ih =>
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith [step i]
  simpa only [Fin.val_last,hb] using lower (Fin.last M)

end Stability.Homogeneous
