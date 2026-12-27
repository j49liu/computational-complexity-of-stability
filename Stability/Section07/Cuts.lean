import Stability.Section07.Turns

/-! First hits of argument levels, and the geometric data required
between consecutive hits. We track the first complete epoch after the
initial partial turn. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Filter Topology Real Set PortWalk Rates.Universal

def Cut (φ : ℝ → ℝ) (b t : ℝ) :=
  0 ≤ t ∧ φ t = b ∧ ∀ s, 0 ≤ s → b ≤ φ s → t ≤ s

namespace Cut
variable {φ : ℝ → ℝ} {a b t : ℝ}

theorem exists_of_reaches (hc : ContinuousOn φ (Ici 0)) (h₀ : φ 0 ≤ b)
    (ht : 0 ≤ t) (hh : b ≤ φ t) : ∃ u, Cut φ b u := by
  let S := Ici 0 ∩ φ ⁻¹' {b}
  have hs : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hit {s : ℝ} (hs : 0 ≤ s) (he : b ≤ φ s) : ∃ v ∈ S, v ≤ s := by
    obtain ⟨v,hv,h⟩ := intermediate_value_Icc hs (hc.mono Icc_subset_Ici_self) ⟨h₀,he⟩
    exact ⟨v,⟨hv.1,h⟩,hv.2⟩
  obtain ⟨u,hu,_⟩ := hit ht hh
  have hl := hs.isLeast_csInf ⟨u,hu⟩ ⟨0,fun _ h => h.1⟩
  refine ⟨sInf S,hl.1.1,hl.1.2,fun s hs he => ?_⟩
  obtain ⟨v,hv,hvs⟩ := hit hs he
  exact (hl.2 hv).trans hvs

theorem before (h : Cut φ b t) (ha : 0 ≤ a) (ht : a ≤ t) : φ a ≤ b := by
  by_contra! hn
  have he := le_antisymm ht (h.2.2 _ ha hn.le)
  exact hn.ne (he ▸ h.2.1.symm)

end Cut

/-- No return below a cut whose velocity is positive whenever the cut
is reached. A solution may stall or move backwards elsewhere. -/
theorem no_reverse {φ v : ℝ → ℝ} {a b t : ℝ}
    (hc : ContinuousOn φ (Ici 0)) (hd : ∀ s, 0 < s → HasDerivAt φ (v s) s)
    (hi : φ 0 ≠ b) (hp : ∀ s, 0 < s → φ s = b → 0 < v s)
    (ha : 0 ≤ a) (he : b ≤ φ a) (ht : a ≤ t) : b ≤ φ t := by
  by_cases h : a = 0
  · subst a
    have h₀ := lt_of_le_of_ne he (Ne.symm hi)
    by_cases h' : t = 0
    · rwa [h']
    have h₁ := lt_of_le_of_ne ht (Ne.symm h')
    have hn := (hc 0 (mem_Ici.mpr le_rfl)).eventually (lt_mem_nhds h₀)
    have hn' := hn.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨p,⟨hp₁,hp₂⟩,hp₃⟩ :=
      ((eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds h₁))).and hn').exists
    exact no_reverse_aux hc hd hp hp₁ hp₃.le hp₂.le
  exact no_reverse_aux hc hd hp (lt_of_le_of_ne ha (Ne.symm h)) he ht
where
  no_reverse_aux {x : ℝ} (hc : ContinuousOn φ (Ici 0))
      (hd : ∀ s, 0 < s → HasDerivAt φ (v s) s)
      (hp : ∀ s, 0 < s → φ s = b → 0 < v s)
      (hx : 0 < x) (he : b ≤ φ x) (ht : x ≤ t) : b ≤ φ t := by
    apply neg_le_neg_iff.mp
    refine image_le_of_deriv_right_lt_deriv_boundary (a := x) (b := t)
      (f := fun s => -φ s) (f' := fun s => -v s) (B := fun _ => -b) (B' := fun _ => 0)
      (hc.neg.mono (fun _ h => hx.le.trans h.1))
      (fun s h => (hd s (hx.trans_le h.1)).neg.hasDerivWithinAt)
      (neg_le_neg he) (fun _ => hasDerivAt_const _ _)
      (fun s h hh => neg_neg_of_pos (hp s (hx.trans_le h.1) (neg_inj.mp hh)))
      (right_mem_Icc.mpr ht)

namespace Frame
variable {e n : ℕ} {K : ℝ} {B : Frame e K} {u : ℝ → Space n} {φ : ℝ → ℝ}

/-- A decoded itinerary supplies one inspection in each completed
epoch and a nonhalting run when the input eventually stabilizes. -/
def Itinerary (B : Frame e K) (u : ℝ → Space n) (φ : ℝ → ℝ) :=
  ∃ (t : ℕ → ℝ) (j : ℕ → ℕ),
    (∀ (i : ℕ) a b, Cut φ ((i+1:ℝ)*B.w) a → Cut φ ((i+2:ℝ)*B.w) b →
      a ≤ t i ∧ t i ≤ b ∧ (i+1:ℝ)*B.w ≤ φ (t i) ∧ B.Reading (j i) (radius (u (t i))^2)) ∧
    ((∀ i : ℕ, ∃ s, Cut φ ((i+1:ℝ)*B.w) s) →
      ∀ l, (∀ᶠ i in atTop, j i = l) → ¬ U e l)

theorem Itinerary.crossings (h : B.Itinerary u φ) (hc : ContinuousOn φ (Ici 0))
    (h₀ : φ 0 ≤ B.w) : B.Crossings u φ := by
  obtain ⟨t,j,ha,hl⟩ := h
  have hcuts (i : ℕ) (hs : ∃ s, 0 ≤ s ∧ (i+2:ℝ)*B.w ≤ φ s) :
      (∃ a, Cut φ ((i+1:ℝ)*B.w) a) ∧ ∃ b, Cut φ ((i+2:ℝ)*B.w) b := by
    obtain ⟨s,hs,he⟩ := hs
    have hp := B.turn
    have hh : 0 ≤ (i:ℝ)*B.w := by positivity
    exact ⟨Cut.exists_of_reaches hc (by linarith) hs (by linarith),
      Cut.exists_of_reaches hc (by linarith) hs he⟩
  refine ⟨t,j,fun i hi => ?_,fun he => hl (fun i => (hcuts i (he i)).1)⟩
  obtain ⟨⟨a,h₁⟩,b,h₂⟩ := hcuts i hi
  obtain ⟨h₃,h₄,h₅,h₆⟩ := ha i a b h₁ h₂
  have hp := h₁.1.trans h₃
  exact ⟨hp,h₅,h₂.before hp h₄,h₆,fun s hs hh => h₄.trans (h₂.2.2 s hs hh)⟩

end Frame
end Stability.Radial
