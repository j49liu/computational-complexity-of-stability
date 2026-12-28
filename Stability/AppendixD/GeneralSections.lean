import Stability.AppendixD.GeneralTurns
import Stability.AppendixD.Geometry.Basic
import Stability.AppendixD.Arithmetic.Interface
import Stability.Section01.IsolatedLocal

/-! # Radial crossings and launches in the general construction

Time in the following estimates is physical time. The continuous
angle θ counts complete clock turns. Each short piece has a uniform
upper bound on its logarithmic gain.
-/

noncomputable section
namespace Stability.Isolation.Passage
open Plane Real Set Filter Topology

structure Sections (G η a b : ℝ) (x : ℝ → ℝ) : Prop where
  data : ∃ (θ p : ℝ → ℝ) (h τ C s M δ : ℝ),
    ContinuousOn θ (Icc a b) ∧ MonotoneOn θ (Icc a b) ∧
    0 ≤ δ ∧ 0 ≤ M ∧ 2*δ + 2*(1024*η*M) < log 2 ∧ τ * |G| ≤ M ∧
    (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → θ v ≤ θ u + 1 → log (x v) - log (x u) ≤ δ) ∧
    (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ∀ j : ℤ, θ u = j → θ v = θ u + 1 →
      Turn h τ C s G (p u) (p v) (x u) (x v))

theorem Sections.exclude {x : ℝ → ℝ} {G η a b : ℝ}
    (t : Sections G η a b x) (hg : G ≤ η/2) (hη : 0 < η) (hab : a ≤ b)
    (ha : x a = η) (hb : x b = 2*η) (hr : MapsTo x (Icc a b) (Icc η (2*η))) : False := by
  obtain ⟨θ,p,h,τ,C,s,M,δ,hc,hm,hd,hM,hbgt,hk,hs,hf⟩ := t.data
  have he := segment (y := fun t => log (x t)) (p := p) (β := 1024*η*M) hab hc hm
    (by positivity) hd hs (fun u hu v hv huv j hj he =>
      (hf u hu v hv huv j hj he).charge (hr hu) hg hk)
  rw [ha,hb,Real.log_mul (by norm_num) hη.ne'] at he
  linarith

/-- A relation R records the successive sections and the continuous
lift of the corrected phase. It need only produce the next turn when
the whole trajectory stays strictly below the target. -/
def Launch (x : ℝ → ℝ) (G s η C : ℝ) : Prop :=
  x 0 = √s ∧ ∃ (R : ℝ → ℝ → Prop) (h τ : ℝ),
    0 < h ∧ 0 < τ ∧ R 0 π ∧ ∀ t a, 0 ≤ t → R t a → x t ∈ Icc (√s) η →
      cos a ≤ -9/10 → ∃ t' b, 0 ≤ t' ∧ R t' b ∧ 0 < x t' ∧ Turn h τ C s G a b (x t) (x t')

theorem Launch.hit {x : ℝ → ℝ} {G s η C γ : ℝ} (t : Launch x G s η C)
    (hg : 2*γ ≤ G) (hg' : 0 < γ) (hk : C*η ≤ γ/4) (hs : (C+1)*√s ≤ γ/4)
    (hs' : 0 < s) : ∃ t, 0 ≤ t ∧ η ≤ x t := by
  obtain ⟨hx,R,h,τ,hh,ht,h₀,step⟩ := t
  by_contra! hn
  let d := h*τ*(γ/2*√s)
  have hd : 0 < d := by unfold d; positivity
  have hgain (i : ℕ) : ∃ r a, 0 ≤ r ∧ R r a ∧ cos a ≤ -9/10 ∧
      √s ≤ x r ∧ log (√s) + i*d ≤ log (x r) := by
    induction i with
    | zero => exact ⟨0,π,le_rfl,h₀,by rw [cos_pi]; norm_num,hx.ge,by simp [hx]⟩
    | succ i ih =>
      obtain ⟨r,a,hr,ha,hc,hx',hy⟩ := ih
      have hm := show x r ∈ Icc (√s) η from ⟨hx',(hn r hr).le⟩
      obtain ⟨r',b,hr',hb,hp,hu⟩ := step r a hr ha hm hc
      obtain ⟨ht',hy'⟩ := hu.grow hc hm hg hg' hk hs
      change d ≤ _ at hy'
      refine ⟨r',b,hr',hb,ht',?_,by rw [Nat.cast_succ]; linarith⟩
      exact hx'.trans ((Real.log_le_log_iff (by linarith [sqrt_pos.mpr hs']) hp).mp
        (by linarith))
  obtain ⟨i,hi⟩ := exists_nat_gt ((log η - log (√s))/d)
  obtain ⟨r,_,hr,_,_,hx',hy⟩ := hgain i
  have hlt := Real.log_lt_log (lt_of_lt_of_le (sqrt_pos.mpr hs') hx') (hn r hr)
  linarith [(div_lt_iff₀ hd).mp hi]

end Stability.Isolation.Passage
