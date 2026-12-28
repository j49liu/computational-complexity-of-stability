import Stability.AppendixD.HomMotion

/-! # Signed gain over a homogeneous turn -/
noncomputable section
namespace Stability.Isolation.Physical.HomMotion
open Plane LocalFlow Real Set Filter Topology Passage ClockTime Stability.Isolation.Geometry
open Offsets (Plan M)

variable {B : ℕ → ℝ → ℝ} {p : Plan (fun e σ => factor (B e) σ) (fun _ _ => -1)}
  {m : Model} {x : State} {e : ℕ} {z : p.Choice} {σ a b K : ℝ}
  {r : Track z e σ m x}

private theorem mean (r : Track z e σ m x) (hθ : r.l.θ b = r.l.θ a + 2*π) :
    let h := height (M p.L) σ;
    let I := r.wave.radial.mean r.l.θ a b (r.phase a);
    -h*cos (2*r.phase a) - h/8 ≤ I ∧ I ≤ -h*cos (2*r.phase a) + h/8 := by
  have h := z.second r.pos r.small.le
  simp only [mul_neg_one] at h
  exact h.hom (z.small e σ r.pos r.small.le).hom_tol (height_pos _ r.pos).le hθ (r.phase a)

variable (d : HomMotion r K)
include d

theorem revolutions :
    Revolutions r.l r.phase (height (M p.L) σ) (factor (B e) σ) 1 := by
  refine ⟨r.data,r.positive,r.inside,zero_le_one,fun _ => d.advance,
    fun _ _ ha hab hl hθ => (d.partialTurn ha hab hl hθ).1,?_⟩
  intro a b ha hab hl hθ
  have h := d.exactPhase ha hab hl hθ.le (le_refl 0)
  have hh := height_pos (M p.L) r.pos
  have hs := z.step r.pos r.small.le d.floor h hθ r.wave.phase.nonneg
    (div_nonneg (mul_nonneg hh.le r.pos.le) (by norm_num))
  refine h.homogeneous r.wave.radial (r.log_cont ha hl) ?_ hh (r.pos.trans_le d.floor) hs
    (z.small e σ r.pos r.small.le).hom_upper (mean r hθ).2
  intro t ht
  have hn := ha.trans ht.1.le
  have hv := live_earlier hl hn ht.2.le
  exact ⟨_,_,r.l.clock t hn hv,r.log_deriv hn hv,(r.speed hn hv).le,(d.radial hn hv).1⟩

theorem lower (hk : K ≤ densityBound (M p.L) σ z.A)
    (hk' : K ≤ height (M p.L) σ*σ/1024) (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : Live m.field x b) (hθ : r.l.θ b = r.l.θ a + 2*π) :
    let h := height (M p.L) σ;
    -h*cos (2*r.phase a) - h/4 ≤ heightAt m x b - heightAt m x a := by
  have h := d.exactPhase ha hab hl hθ.le d.nonneg
  refine h.lower r.wave.radial (r.log_cont ha hl) ?_
    ((z.small e σ r.pos r.small.le).hom_lower hk hk') (mean r hθ).1
  intro t ht
  have hn := ha.trans ht.1.le
  have hv := live_earlier hl hn ht.2.le
  exact ⟨_,_,r.l.clock t hn hv,r.log_deriv hn hv,(r.speed hn hv).le,(d.radial hn hv).2⟩

theorem sections (hk : K ≤ densityBound (M p.L) σ z.A)
    (hk' : K ≤ height (M p.L) σ*σ/1024) {t : ℕ → ℝ} (ht : SectionsAt r.l t) (i : ℕ) :
    let h := height (M p.L) σ;
    -h*cos (2*r.phase (t i)) - h/4 ≤ heightAt m x (t (i+1)) - heightAt m x (t i) := by
  obtain ⟨ha,hl,he⟩ := ht.2 i
  obtain ⟨hb,hb',he'⟩ := ht.2 (i+1)
  have hh : r.l.θ (t (i+1)) = r.l.θ (t i) + 2*π := by rw [he',he,Nat.cast_succ]; ring
  exact d.lower hk hk' ha (d.revolutions.order ha hb hl (by linarith [pi_pos])) hb' hh

end Stability.Isolation.Physical.HomMotion
