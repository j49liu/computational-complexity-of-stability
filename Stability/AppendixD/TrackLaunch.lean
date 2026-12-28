import Stability.AppendixD.Track

/-! # Prescribing the initial corrected phase -/
noncomputable section
namespace Stability.Isolation.Physical
open Real Stability.Isolation.Geometry Offsets

theorem Data.launch {f g : Test} {p : Plan f g} {m : Model}
    {σ R : ℝ} {e : ℕ} {z : p.Choice} (d : Data m)
    (hc : m.c = z.limit e) (hs : 0 < σ) (hu : σ < z.limit e)
    (hR : 0 < R) (ψ : ℝ) :
    ∃ (x : State) (r : Track z e σ m x), X x = R ∧ r.phase 0 = ψ ∧ r.l.θ 0 = 0 := by
  have hu' : σ < m.c := by rwa [hc]
  obtain ⟨v,w,hv,hw,h⟩ := choose_moduli (hs.trans hu') hs hu' hR
  let φ := ψ + (z.oscillation hs hu.le).P 0 - 2
  let x := point v w (0/2) (φ/2)
  obtain ⟨hr,hp⟩ : X x = R ∧ s m.c x = σ := h _ _
  obtain ⟨l,ht,he⟩ := d.angles_from (u := 0) (v := φ) (hp.trans_lt hu')
    (by simp only [x,Z_point,W_point,sqrt_sq hv.le,sqrt_sq hw.le])
  refine ⟨x,⟨d,hc,hs,hu,hp,l⟩,hr,?_,ht⟩
  simp only [Track.phase,Track.wave,ht,he,φ]
  ring

end Stability.Isolation.Physical
