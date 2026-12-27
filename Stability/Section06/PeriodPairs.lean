import Stability.Section06.PeriodMarker
import Stability.Section06.PeriodDivide

/-! Each of the three types of zero set has two labels. The two
defining functions have disjoint zeros and a smooth nonvanishing
quotient. For ratio cuts we also take a positive square root. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology Real
variable {ι : Type} [Fintype ι] {S : Set (Point ι)} {f b : Point ι → ℝ}

structure Pairing (S : Set (Point ι)) (f b a c g : Point ι → ℝ) : Prop where
  pos : Marker S f b a
  neg : Marker S f (fun x => -b x) c
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 g x
  factor : ∀ x ∈ S, f x = a x*c x*g x
  unit : ∀ x ∈ S, g x ≠ 0

variable {a c g : Point ι → ℝ}

theorem Pairing.sep (h : Pairing S f b a c g) (x) (hx : x ∈ S) : Sep (a x) (c x) := by
  rw [sep_iff]
  by_cases ha : a x = 0
  · exact .inr (fun hc => by linarith [((h.pos.zero _ hx).mp ha).2,((h.neg.zero _ hx).mp hc).2])
  exact .inl ha

theorem Pairing.sq_sep (h : Pairing S f b a c g) (x) (hx : x ∈ S) :
    Sep (a x ^ 2) (c x ^ 2) := by
  rw [sep_iff]
  exact ((sep_iff _ _).mp (h.sep x hx)).imp (pow_ne_zero _) (pow_ne_zero _)

theorem Pairing.nonzero (h : Pairing S f b a c g) (x) (hx : x ∈ S) (hf : f x ≠ 0) :
    a x * c x ≠ 0 :=
  fun he => hf (by rw [h.factor x hx,he,zero_mul])

def BothSides (S : Set (Point ι)) (f b : Point ι → ℝ) :=
  (∃ s, Side S f b s) ∧ ∃ t, Side S f (fun x => -b x) t

theorem pairing (hs : IsOpen S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (hb : ∀ x ∈ S, ContDiffAt ℝ 1 b x)
    (ht : ∀ x ∈ S, f x = 0 → fderiv ℝ f x ≠ 0)
    (hn : ∀ x ∈ S, f x = 0 → b x ≠ 0) (h : BothSides S f b) :
    ∃ a c g, Pairing S f b a c g := by
  obtain ⟨⟨s,hs'⟩,⟨t,ht'⟩⟩ := h
  obtain ⟨a,ha⟩ := marker hf hb hn hs'
  obtain ⟨c,hc⟩ := marker hf (fun x hx => (hb x hx).neg)
    (fun x hx hz => neg_ne_zero.mpr (hn x hx hz)) ht'
  have he (x) (hx : x ∈ S) : f x = 0 ↔ a x * c x = 0 := by
    rw [mul_eq_zero,ha.zero x hx,hc.zero x hx]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hn x hx h) with h'|h'
      · exact .inr ⟨h,neg_pos.mpr h'⟩
      exact .inl ⟨h,h'⟩
    exact fun h => h.elim And.left And.left
  have hd (x) (hx : x ∈ S) : Sep (a x) (c x) := by
    rw [sep_iff]
    by_cases h : a x = 0
    · exact .inr fun h' => by linarith [((ha.zero x hx).mp h).2,((hc.zero x hx).mp h').2]
    exact .inl h
  obtain ⟨g,hg,hg',hu⟩ := divide_pair S hs f a c hf ha.smooth hc.smooth (regular_dense S hs _ ht)
    he hd ha.unit hc.unit
  exact ⟨a,c,g,ha,hc,hg,hg',hu⟩

def root (a : Point ι → ℝ) (x : Point ι) := √(2+a x)

theorem Marker.root_smooth (h : Marker S f b a) (x) (hx : x ∈ S) :
    ContDiffAt ℝ 1 (root a) x := by
  have he := (abs_le.mp (h.small x hx)).1
  exact (contDiffAt_const.add (h.smooth x hx)).sqrt (by simp; linarith)

theorem Marker.root_eq (h : Marker S f b a) (x) (hx : x ∈ S) :
    (root a x)^2-2 = a x := by
  unfold root
  rw [sq_sqrt (by linarith [(abs_le.mp (h.small x hx)).1])]
  ring

end Stability.Period.Routing
