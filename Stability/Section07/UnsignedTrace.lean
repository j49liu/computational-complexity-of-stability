import Stability.Section07.UnsignedEpoch

/-! Transfer complete epochs and their two displays across a signed
reparametrization. At the second display every visit to the selected
clock value gives the same reading. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Probe.Site
open Sensor Transport
variable {K : ℝ} {Z : Site K} {e i : ℕ} {x y : ℝ} {u v : ℝ → U} {d σ φ θ : ℝ → ℝ}

structure Trace (Z : Site K) (e : ℕ) (u : ℝ → U) (σ d φ : ℝ → ℝ)
    (v : ℝ → U) (θ : ℝ → ℝ) : Prop extends Z.Traversal e u σ d φ where
  ref : ∀ s, v s ∈ Z.R.N → HasDerivAt v (field Z.L.G (Z.param e) (v s)) s
  continuous : Continuous θ
  retrace : EqOn u (v ∘ σ) (Ici 0)
  lift : EqOn φ (θ ∘ σ) (Ici 0)

theorem Traversal.trace (H : Z.Traversal e u σ d φ) (hb : Bornology.IsBounded Z.R.N) :
    ∃ v θ, Z.Trace e u σ d φ v θ := by
  have hG : ContDiff ℝ 1 (field Z.L.G (Z.param e)) :=
    contDiff_pi.mpr fun _ => Inspection.regular _ _
  have hg : Continuous (Z.turn e) :=
    continuous_const.mul (Inspection.regular _ _).continuous
  obtain ⟨v,θ,_,hv,hθ,hu,hφ⟩ := straighten hb hG hg H.path H.clock H.rate H.phase
    H.zero H.active H.speed H.move H.spin
  exact ⟨v,θ,H,hv,continuous_iff_continuousAt.mpr fun s => (hθ s).continuousAt,hu,hφ⟩

namespace Trace
variable (H : Z.Trace e u σ d φ v θ)
include H

theorem image (hx : Cut φ (Z.mark i) x) : 0 < σ x ∧ Cut θ (Z.mark i) (σ x) :=
  cut_image H.clock H.zero H.lift hx (H.first i) (H.speed _ (H.time_pos hx)) (H.crosses hx).2

theorem order (hx : Cut φ (Z.mark i) x) (hy : Cut φ (Z.mark (i+1)) y) :
    x < y ∧ σ x < σ y := by
  have lt {f : ℝ → ℝ} {s t : ℝ} (hs : Cut f (Z.mark i) s) (ht : Cut f (Z.mark (i+1)) t) :
      s < t := by
    apply lt_of_le_of_ne (hs.2.2 t ht.1 ((Z.mark_lt i).le.trans_eq ht.2.1.symm))
    rintro rfl
    exact (Z.mark_lt i).ne (hs.2.1.symm.trans ht.2.1)
  exact ⟨lt hx hy,lt (H.image hx).2 (H.image hy).2⟩

theorem hit (hx : Cut φ (Z.mark i) x) (hy : Cut φ (Z.mark (i+1)) y) {s : ℝ}
    (hs : s ∈ Icc (σ x) (σ y)) : ∃ t ∈ Icc x y, σ t = s :=
  intermediate_value_Icc (H.order hx hy).1.le (H.clock.mono (fun _ ht => hx.1.trans ht.1)) hs

theorem epoch (hx : Cut φ (Z.mark i) x) (hy : Cut φ (Z.mark (i+1)) y) :
    Z.Epoch e v (σ x) (σ y) := by
  have ha {a : ℝ} {j : ℕ} (hh : Cut φ (Z.mark j) a) : Ray (Z.L.Q (Z.param e) (v (σ a))) := by
    rw [← Function.comp_apply (f := v),← H.retrace hh.1]
    exact (H.crosses hh).1
  refine ⟨(H.order hx hy).2,?_,ha hx,ha hy,?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := H.hit hx hy hs
    have ht' := hx.1.trans ht.1
    have hn : v (σ t) ∈ Z.R.N := by
      have he : u t = v (σ t) := H.retrace ht'
      rw [← he]
      exact H.active t ht'
    exact ⟨hn,H.ref _ hn⟩
  intro s hs
  obtain ⟨t,ht,rfl⟩ := H.hit hx hy (Ioo_subset_Icc_self hs)
  have ht' : t ∈ Ioo x y :=
    ⟨lt_of_le_of_ne ht.1 (fun h => hs.1.ne (congrArg σ h)),
      lt_of_le_of_ne ht.2 (fun h => hs.2.ne (congrArg σ h))⟩
  have hh := H.no_ray hx hy ht'
  rw [H.retrace (hx.1.trans ht.1)] at hh
  exact hh

theorem passage (hx : Cut φ (Z.mark i) x) (hy : Cut φ (Z.mark (i+1)) y) {j n : ℕ}
    (h : Z.Displays e j n v (σ x) (σ y)) : Z.passage e j n u σ x y := by
  obtain ⟨⟨s,hs,ha⟩,r,hr,hb⟩ := h
  obtain ⟨t,ht,rfl⟩ := H.hit hx hy hs
  refine ⟨⟨t,ht,?_⟩,r,hr.1,hr.2,fun w hw he => ?_⟩
  · rw [H.retrace (hx.1.trans ht.1)]
    exact ha
  rw [H.retrace (hx.1.trans hw.1),Function.comp_apply,he]
  exact hb

theorem unbounded {t : ℕ → ℝ} (ht : ∀ i, Cut φ (Z.mark i) (t i)) :
    Tendsto (σ ∘ t) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    H.continuous.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (M/Z.B.w)
  filter_upwards [eventually_ge_atTop n] with i hi
  by_contra! hn'
  have hh := H.image (ht i)
  have h := hM _ ⟨hh.1.le,hn'.le⟩
  rw [hh.2.2.1,mark,Real.norm_eq_abs] at h
  have hh' := (div_lt_iff₀ Z.B.turn).mp (hn.trans_le (Nat.cast_le.mpr hi))
  linarith [le_abs_self (((i:ℝ)+1)*Z.B.w),Z.B.turn]

end Trace
end Probe.Site
end Stability.Radial.Lift
