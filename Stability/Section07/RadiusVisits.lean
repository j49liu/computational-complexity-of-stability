import Stability.Section07.Model
import Stability.Section07.RunSpace

/-! # Lemma 7.1. Growth and recurrent visits to one inspection band -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Filter Topology Set Rates.Universal

variable {n e : ℕ} {K : ℝ} {F : Space n → Space n} {x : Space n}
  {A : Law F} {B : Frame e K} {b : Budget} {u : ℝ → Space n}

namespace Frame

theorem Reading.strict {i : ℕ} {s : ℝ} (h : B.Reading i s) :
    |s / B.S.q i - 1| < B.δ := by
  obtain ⟨j,d₁,d₂,hd₁,h₁,h₂,hd₂,hd,hs⟩ := h
  have he := Angle.static_test zero_lt_one B.large B.small B.near₁ B.near₂ hd₁ h₁ h₂
  subst j
  exact Angle.radial_test B.positive B.small hd (hd₂ rfl) hs

/-- The first crossings of increasing phase levels eventually lie beyond
every bounded time interval, even if the phase sometimes decreases. -/
theorem recurrent {φ : ℝ → ℝ} (h : A.Angle x u φ) (hc : B.Crossings u φ)
    {c : ℝ} (hp : 0 < c) (hb : ∀ s, 0 ≤ s → c ≤ radius (u s)) :
    ∃ i, ¬ U e i ∧ ∀ T : ℝ, ∃ t, 0 ≤ t ∧ T < t ∧
      |radius (u t)^2 / B.S.q i - 1| < B.δ := by
  obtain ⟨t,j,hj,hm⟩ := hc
  have ht (i : ℕ) := hj i (h.reaches hp hb _)
  obtain ⟨l,hl⟩ := constant_tail B.S (f := j) (s := fun i => radius (u (t i))^2)
    (sq_pos_of_pos hp) (fun i => B.mark (ht i).2.2.2.1)
    (fun i => pow_le_pow_left₀ hp.le (hb _ (ht i).1) 2)
    (fun i => step h (ht i) (ht (i+1)))
  refine ⟨l,hm (fun _ => h.reaches hp hb _) l hl,fun T => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (h.cont.mono Icc_subset_Ici_self)
  obtain ⟨i,hi,hlarge⟩ := (hl.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (C / B.w)))).exists
  refine ⟨t i,(ht i).1,?_,hi ▸ (ht i).2.2.2.1.strict⟩
  by_contra! hle
  have hbound : φ (t i) ≤ C := hC (mem_image_of_mem φ ⟨(ht i).1,hle⟩)
  linarith [(div_lt_iff₀ B.turn).mp hlarge,(ht i).2.1,B.turn]

end Frame

namespace Network
variable (h : Network A B b) (hf : LocallyLipschitz F)
include h hf

theorem recurrent (hu : ODE.Solves F x u) (hn : ¬ Tendsto u atTop (𝓝 0)) :
    ∃ i, ¬ U e i ∧ ∀ T : ℝ, ∃ t, 0 ≤ t ∧ T < t ∧
      |radius (u t)^2 / B.S.q i - 1| < B.δ := by
  have hx : ¬ ODE.Basin F x := by
    rintro ⟨v,hv,hv₀⟩
    exact hn (hv₀.congr' ((eventually_ge_atTop 0).mono fun _ ht => hv.unique hu hf ht))
  obtain ⟨c,hc,hb⟩ := (h.model hf (RunSpace.machine e)).floor_of_failure hx hu
  obtain ⟨a,ha,he⟩ := A.entry hu
  have hne : u a ≠ 0 := by
    intro hz
    have := hb a ha
    rw [hz,radius_zero] at this
    exact hc.not_ge this
  obtain ⟨φ,hh,_,ht⟩ := h.turns hf (translate hu ha) hne he
  obtain ⟨i,hi,hvisit⟩ := Frame.recurrent hh ht hc (fun t ht => hb _ (add_nonneg ha ht))
  refine ⟨i,hi,fun T => ?_⟩
  obtain ⟨t,ht,hT,hmark⟩ := hvisit T
  exact ⟨a+t,add_nonneg ha ht,by linarith,hmark⟩

/-- The gain bound holds for all forward solutions. Each nonconvergent
solution visits the strict band of a single missing input at arbitrarily
large physical times. -/
theorem lemma_7_1 (hu : ODE.Solves F x u) :
    (∀ t, 0 ≤ t → radius (u t) ≤ K * radius x) ∧
    (¬ Tendsto u atTop (𝓝 0) → ∃ i, ¬ U e i ∧ ∀ T : ℝ, ∃ t, 0 ≤ t ∧ T < t ∧
      |radius (u t)^2 / Angle.scale 1 B.R (e + B.T i) - 1| < B.δ) := by
  refine ⟨fun t ht => ?_,h.recurrent hf hu⟩
  simpa only [hu.1] using (h.model hf (RunSpace.machine e)).growth hu le_rfl ht

end Network
end Stability.Radial
