import Stability.AppendixD.HomTurns
import Stability.AppendixD.Physical.Ratios
import Stability.AppendixD.Compiler.Bounds
import Stability.AppendixD.Compiler.Continuity

/-! # Physical trajectories of the homogeneous polynomial family

The large positive excursions use only levels close to zero. There,
the extra inward term is small compared with the mean over a turn.
-/
noncomputable section
namespace Stability.Isolation.Compiler.Rows
open Plane LocalFlow Real Set Filter Topology Passage ClockTime GeneralScale
open Stability.Isolation.Geometry Physical Offsets

variable {B G : Test} {p : Plan (fun e σ => factor (B e) σ) (fun _ _ => -1)}
  {x : State} {e ℓ : ℕ} {z : p.Choice} {σ K : ℝ} (d : Rows z)

theorem motion (h : Arithmetic.Tests B G) (r : Track z e σ (d.table.homogeneous ℓ e) x)
    (hk : 0 ≤ K) (hd : ∀ y, s (z.limit e) y = σ → σ^(q p) / d.D e y ≤ K) :
    HomMotion r K := by
  refine ⟨hk,le_add_of_nonneg_right (h.nonneg e _ (inv_pos.mpr r.pos)),
    fun t ht hl => (r.hom_ratios d ht hl).1,?_⟩
  intro t ht hl
  obtain ⟨_,he,hD⟩ := r.hom_ratios d ht hl
  rw [he]
  exact ⟨div_nonneg (pow_nonneg r.pos.le _) hD.le,hd _ (r.parameter_at ht hl)⟩

theorem hom_arcs (h : Arithmetic.Tests B G)
    (hf : LocallyLipschitz (d.table.homogeneous ℓ e).field) :
    HomData (d.table.homogeneous ℓ e) (B e) := by
  let m := d.table.homogeneous ℓ e
  have hd : Data m := d.valid.hom_data_lip hf
  have hc : m.c = z.limit e := rfl
  constructor
  · refine ⟨1,zero_le_one,?_⟩
    intro x hs hu
    obtain ⟨l⟩ := hd.angles hu
    let r : Track z e (s m.c x) m x := ⟨hd,hc,hs,hu,rfl,l⟩
    obtain ⟨K,hk,hl⟩ := d.fixed_loss r.small r.pos
    have v := (d.motion h r hk hl).revolutions
    exact ⟨_,v.solution,v.trace⟩
  have he : ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ σ < z.limit e :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (z.positive e)))
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually he,
    tendsto_inv_atTop_nhdsGT_zero.eventually (noise_height (M p.L)),
    tendsto_inv_atTop_nhdsGT_zero.eventually (d.loss e)] with w hw hv hL
  obtain ⟨hs,hu⟩ := hw
  have ho := (hu.trans (z.lt_one e)).le
  intro R hR
  obtain ⟨x,r,hr,hp,_⟩ := hd.launch hc hs hu hR (π/2)
  have hk : 0 ≤ noise (M p.L) w⁻¹ :=
    mul_nonneg (pow_nonneg hs.le _) (pow_nonneg hs.le _)
  have hl : ∀ y, s (z.limit e) y = w⁻¹ → (w⁻¹)^(q p) / d.D e y ≤ noise (M p.L) w⁻¹ := by
    intro y hy
    rw [noise,damping,← pow_add]
    exact (hL y hy).trans (pow_le_pow_of_le_one hs.le ho (by omega))
  have v := d.motion h r hk hl
  obtain ⟨t,ht⟩ := v.revolutions.steps
  refine ⟨x,_,r.phase ∘ t,heightAt m x ∘ t,t,height (M p.L) w⁻¹,hr,v.revolutions.solution,
    ?_,?_,?_,v.revolutions.turns ht,v.sections (noise_density _ z.pos hs ho) hv ht⟩
  · simp only [Function.comp_apply,ht.1,hp,cos_pi_div_two]
  · simp only [Function.comp_apply,ht.1,heightAt,Physical.radius,hd.start,hr]
  intro i
  obtain ⟨hn,ht',_⟩ := ht.2 i
  exact ⟨hn,r.active hn ht',rfl⟩

end Stability.Isolation.Compiler.Rows
