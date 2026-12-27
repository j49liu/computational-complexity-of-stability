import Stability.Section06.PeriodRemainder

/-! The smooth data used in rational reconstruction are obtained from
the positions, signs and transverse derivatives of the crossings. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S K : Set (Point ι)} {p : Point ι → Point Output}

def assemble (a b c d e f r u : ℝ) : Data
  | .rp => a
  | .rm => b
  | .qp => c
  | .qm => d
  | .hp => e
  | .hm => f
  | .H => r
  | .u => u
  | _ => 0

set_option maxHeartbeats 1500000 in
theorem Crossings.presentation (h : Crossings S p) :
    ∃ s, Presentation S p s := by
  obtain ⟨⟨a,b,H,h₁⟩,⟨c,d,Q,h₂⟩,⟨e,f,J,h₃⟩⟩ := h.pairs
  obtain ⟨fp,fm,hfp,hfm,p₁,m₁⟩ := h.first_fits h₁
  obtain ⟨gp,gm,hgp,hgm,p₂,m₂⟩ := h.second_fits h₂
  obtain ⟨rp,rm,hrp,hrm,p₃,m₃⟩ := h.ratio_fits h₃
  let t (x : Point ι) := assemble (a x) (b x) (c x) (d x)
    (root e x) (root f x) (H x) (p x .angle)
  let s (x : Point ι) : Factors :=
    ⟨t x,Q x,J x,rp x,rm x,fp x,fm x,gp x,gm x⟩
  have hc := fun x hx => (h.smooth x hx).continuousAt
  refine ⟨s,h.opened,hc,h.curves,?_,?_,off_dense S p h.opened hc h.first h.second h.ratio⟩
  · intro x hx
    exact ⟨fun i => by
      cases i
      · exact h₁.pos.smooth x hx
      · exact h₁.neg.smooth x hx
      · exact h₂.pos.smooth x hx
      · exact h₂.neg.smooth x hx
      · exact h₃.pos.root_smooth x hx
      · exact h₃.neg.root_smooth x hx
      · exact h₁.smooth x hx
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact h.component _ x hx,
      h₂.smooth x hx,h₃.smooth x hx,hrp x hx,hrm x hx,hfp x hx,hfm x hx,hgp x hx,hgm x hx⟩
  intro x hx
  have hplus : plus (s x).d = e x := h₃.pos.root_eq x hx
  have hminus : minus (s x).d = f x := h₃.neg.root_eq x hx
  have hcut : cut (s x).d = e x * f x := by rw [cut,hplus,hminus]
  have hr := h₁.factor x hx
  have hr' : p x .radius₁ = Routing.r (s x).d := hr
  have hl : e x * f x = 0 → F (s x).d ≠ 0 ∧ G (s x).d ≠ 0 := by
    intro he
    have hL : Factors.split (p x) = 0 := (h₃.factor _ hx).trans (by rw [he,zero_mul])
    have hh := split_cut (h.curves _ hx) (h.disjoint _ hx) hL
    exact ⟨h₁.nonzero _ hx hh.1,h₂.nonzero _ hx hh.2.1⟩
  refine ⟨h₁.sq_sep _ hx,h₂.sq_sep _ hx,?_,?_,?_,?_,h₁.unit x hx,h₂.unit x hx,
    h₃.unit x hx,rfl,hr',h₂.factor x hx,?_,?_,?_,p₁ x hx,m₁ x hx,p₂ x hx,m₂ x hx⟩
  · rw [hplus,hminus]
    exact h₃.sep _ hx
  · rw [sep_iff,hcut]
    exact or_iff_not_imp_left.mpr fun he => (hl (not_ne_iff.mp he)).2
  · rw [sep_iff]
    exact (h.disjoint _ hx).imp (fun hn => pow_ne_zero _ (h₁.nonzero _ hx hn))
      (fun hn => pow_ne_zero _ (h₂.nonzero _ hx hn))
  · rw [sep_iff,hcut]
    exact or_iff_not_imp_right.mpr fun he =>
      mul_ne_zero (pow_ne_zero _ (hl (not_ne_iff.mp he)).1)
        (pow_ne_zero _ (hl (not_ne_iff.mp he)).2)
  · rw [hcut]; exact h₃.factor _ hx
  · rw [← hr',hplus]; exact p₃ _ hx
  rw [← hr',hminus]; exact m₃ _ hx

end Stability.Period.Routing
