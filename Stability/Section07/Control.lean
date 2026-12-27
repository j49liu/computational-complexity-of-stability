import Stability.Section07.Physical

/-! Logarithmic gain and strict loss along trajectories, in physical
time. A unit-ball trajectory bounded away from zero must have unbounded
lifted angle. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Real
variable {n : ℕ} {F : Space n → Space n} {x : Space n} {u : ℝ → Space n}

theorem translate (hu : ODE.Solves F x u) {s : ℝ} (hs : 0 ≤ s) :
    ODE.Solves F (u s) (fun t => u (s+t)) := by
  refine ⟨by simp,fun t ht => ?_⟩
  have hm : MapsTo (fun z => s+z) (Ici 0) (Ici 0) :=
    fun _ hz => add_nonneg hs hz
  have hd : HasDerivWithinAt (fun z => s+z) 1 (Ici 0) t :=
    ((hasDerivAt_id' t).const_add s).hasDerivWithinAt
  simpa only [one_smul,Function.comp_def] using (hu.2 _ (hm ht)).scomp t hd hm

theorem segment_weaken {S : Scales} {a b c H : ℝ}
    (h : Segment S H a c) (hab : a ≤ b) (hp : 0 ≤ H) : Segment S H b c := by
  have hm := mul_le_mul_of_nonneg_left hab hp
  rcases h with h|⟨s,f,m,h₀,he,h⟩
  · exact .inl (h.trans hm)
  exact .inr ⟨s,f,m,h₀.trans hm,he,h⟩

theorem inspections_translate {e : ℕ} {S : Scales} {M : ∀ n, Machine e n}
    {v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : Inspections S M (fun t => v (a+t))) : Inspections S M v := by
  obtain ⟨t,f,ht,hf⟩ := h
  exact ⟨fun i => a+t i,f,fun i => add_nonneg ha (ht i),hf⟩

namespace Law

variable (A : Law F) {t : ℝ}

include A in
theorem cap (hu : ODE.Solves F x u) {R : ℝ} (hR : 1 ≤ R) (hx : radius x ≤ R)
    (ht : 0 ≤ t) : radius (u t) ≤ R := by
  have hp := zero_le_one.trans hR
  have hd (a : ℝ) (ha : 0 ≤ a) :
      HasDerivWithinAt (fun a => radius (u a)^2) (2*dot (u a) (F (u a))) (Ici 0) a :=
    sq_deriv (hu.2 a ha)
  have hi : radius (u 0)^2 ≤ R^2 := by
    rw [hu.1]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hx _
  apply le_of_sq_le_sq _ hp
  refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
    (B := fun _ => R^2) (B' := fun _ => 0)
    (fun a ha => (hd a ha.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun a ha => (hd a ha.1).mono (Ici_subset_Ici.mpr ha.1))
    hi (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr ht)
  intro a _ he
  exact mul_neg_of_pos_of_neg (by norm_num)
    (A.inward _ (hR.trans (le_of_sq_le_sq he.ge (sqrt_nonneg _))))

private theorem descent {a b c : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt g d t ∧ d ≤ -c) :
    g b + c*(b-a) ≤ g a := by
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      DifferentiableWithinAt ℝ (fun t => g t + c*t) (Ioo a b) t ∧
        deriv (fun t => g t + c*t) t ≤ 0 := by
    obtain ⟨d,hd,hle⟩ := h t ht
    have h' := hd.fun_add ((hasDerivAt_id' t).const_mul c)
    exact ⟨h'.differentiableAt.differentiableWithinAt,by rw [h'.deriv]; linarith⟩
  have hm : AntitoneOn (fun t => g t + c*t) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.add (continuousOn_const.mul continuousOn_id))
      (by rw [interior_Icc]; exact fun t ht => (hder t ht).1)
      (by rw [interior_Icc]; exact fun t ht => (hder t ht).2)
  have := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only at this
  linarith

include A in
theorem entry (hu : ODE.Solves F x u) : ∃ t : ℝ, 0 ≤ t ∧ radius (u t) ≤ 1 := by
  by_contra! hn
  have hg := A.damping
  let T := (log (radius (u 0)) + 1)/(A.γ/2)
  have hl := log_pos (hn 0 le_rfl)
  have hT : 0 ≤ T := by unfold T; positivity
  have hd := descent (g := fun t => log (radius (u t))) (c := A.γ/2) hT
    ((radius_cont.comp_continuousOn (hu.2.continuousOn.mono Icc_subset_Ici_self)).log
      (fun t ht => (zero_lt_one.trans (hn t ht.1)).ne')) (by
      intro t ht
      have hne : u t ≠ 0 := by
        intro he
        have h' := hn t ht.1.le
        rw [he,radius_zero] at h'
        linarith
      refine ⟨_,A.log_deriv hu ht.1 hne,(A.outside (hn t ht.1.le).le).trans ?_⟩
      exact neg_le_neg (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (hn t ht.1.le).le)))
  have he : A.γ/2 * T = log (radius (u 0)) + 1 := by
    unfold T
    field_simp
  linarith [log_pos (hn T hT)]

/-- Data for an angular lift, in the unit ball. No radius bound,
crossing, or total variation estimate is assumed. -/
structure Angle (A : Law F) (x : Space n) (u : ℝ → Space n) (φ : ℝ → ℝ) : Prop where
  sol : ODE.Solves F x u
  unit : radius x ≤ 1
  alive : ∀ t : ℝ, 0 ≤ t → u t ≠ 0
  cont : ContinuousOn φ (Ici 0)
  velocity : ∀ t, 0 < t → HasDerivAt φ (A.angular (u t)) t

namespace Angle
variable {A : Law F} {φ : ℝ → ℝ} (h : Angle A x u φ)
include h

theorem pos (ht : 0 ≤ t) : 0 < radius (u t) := radius_pos (h.alive t ht)

theorem inside (ht : 0 ≤ t) : radius (u t) ≤ 1 := A.cap h.sol le_rfl h.unit ht

theorem log_cont : ContinuousOn (fun t => log (radius (u t))) (Ici 0) :=
  (radius_cont.comp_continuousOn h.sol.2.continuousOn).log fun _ ht => (h.pos ht).ne'

theorem loss {a c : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (hc : 0 ≤ c)
    (hb : ∀ s, 0 ≤ s → c ≤ radius (u s)) :
    log (radius (u t)) - φ t + (c ^ A.d * (A.γ/2*(c^2)^(A.k-4*A.J))) * (t-a) ≤
      log (radius (u a)) - φ a := by
  refine descent (g := fun s => log (radius (u s)) - φ s) ht
    ((h.log_cont.sub h.cont).mono (fun _ hy => ha.trans hy.1)) ?_
  intro s hs
  have hp := ha.trans_lt hs.1
  refine ⟨_,(A.log_deriv h.sol hp (h.alive s hp.le)).fun_sub (h.velocity s hp),?_⟩
  rw [← neg_sub (A.angular _) (A.rate _)]
  apply neg_le_neg
  refine le_trans ?_ (A.unit_loss (h.inside hp.le)).1
  have hg := A.damping
  have hs' := hb s hp.le
  gcongr
  exact pow_nonneg (h.pos hp.le).le _

theorem gain {a b : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (hb : φ t - φ a ≤ b) :
    radius (u t)^2 ≤ exp (2*b) * radius (u a)^2 := by
  have hd := h.loss ha ht le_rfl (fun _ _ => (sqrt_nonneg _))
  have hg := A.damping
  have hp : 0 ≤ (0:ℝ) ^ A.d * (A.γ/2*((0:ℝ)^2)^(A.k-4*A.J)) := by positivity
  have hh : log (radius (u t)) ≤ b + log (radius (u a)) := by
    linarith [mul_nonneg hp (sub_nonneg.mpr ht)]
  have hl := exp_le_exp.mpr hh
  rw [exp_log (h.pos (ha.trans ht)),exp_add,exp_log (h.pos ha)] at hl
  have he : exp (2*b) = exp b ^ 2 := by rw [two_mul,exp_add,sq]
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (h.pos (ha.trans ht)).le hl 2

theorem reaches {c : ℝ} (hc : 0 < c) (hb : ∀ s, 0 ≤ s → c ≤ radius (u s))
    (b : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ b ≤ φ t := by
  let l := c ^ A.d * (A.γ/2*(c^2)^(A.k-4*A.J))
  have hg := A.damping
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_id.const_mul_atTop hl).eventually
      (eventually_ge_atTop (b + log (radius (u 0)) - φ 0 - log c)))).exists
  have hd := h.loss le_rfl ht hc.le hb
  refine ⟨t,ht,?_⟩
  unfold l at he
  rw [id_eq] at he
  linarith [log_le_log hc (hb t ht)]

end Angle
end Law
end Stability.Radial

namespace Stability.Radial.Law
open Plane Pad Power Euler Set Filter Topology Real intervalIntegral
variable {n : ℕ} {F : Space n → Space n} {x : Space n} {u : ℝ → Space n} (A : Law F)

/-- Canonical lift, with the initial angle specified in units of λ. -/
def phase (u : ℝ → Space n) (z t : ℝ) := z + ∫ s in (0:ℝ)..t, A.angular (u (max s 0))

@[simp] theorem phase_zero (z : ℝ) : A.phase u z 0 = z := by simp [phase]

theorem angle (hf : LocallyLipschitz F) (hχ : Continuous A.χ)
    (hu : ODE.Solves F x u) (hx : x ≠ 0) (hb : radius x ≤ 1) (z : ℝ) :
    A.Angle x u (A.phase u z) := by
  let v (s : ℝ) := u (max s 0)
  have hc : Continuous v := hu.2.continuousOn.comp_continuous
    (continuous_id.max continuous_const) (fun _ => mem_Ici.mpr (le_max_right _ _))
  have hp (s : ℝ) : 0 < radius (v s) :=
    radius_pos (avoid (t := max s 0) hf A.zero hu hx (le_max_right _ _))
  have hr := radius_cont.comp hc
  have hv : Continuous (fun s => dot (v s) (F (v s))) := by
    have hg := hf.continuous.comp hc
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      ((sep n).symm.continuous.comp hc)).mul ((continuous_apply i).comp
        ((sep n).symm.continuous.comp hg))
  have hβ : Continuous (fun s => A.β (v s)) := by
    have he : (fun s => A.β (v s)) =
        fun s => dot (v s) (F (v s)) / ((radius (v s) ^ A.d) * radius (v s)^2) + A.damp (v s) := by
      funext s
      rw [A.radial,rate]
      have := hp s
      field_simp
      ring
    rw [he]
    have hd : Continuous (fun s => A.damp (v s)) :=
      continuous_const.mul (((hr.pow 2).pow _).add ((hr.pow 2).pow _))
    exact (hv.div ((hr.pow _).mul (hr.pow 2)) (fun s => by
      change radius (v s) ^ A.d * radius (v s)^2 ≠ 0
      have := hp s
      positivity)).add hd
  have ha : Continuous (fun s => A.angular (v s)) :=
    (hr.pow _).mul ((hχ.comp hc).mul hβ)
  have hd (t : ℝ) : HasDerivAt (A.phase u z) (A.angular (v t)) t :=
    (integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt).const_add z
  refine ⟨hu,hb,fun _ ht => avoid hf A.zero hu hx ht,
    fun t _ => (hd t).continuousAt.continuousWithinAt,fun t ht => ?_⟩
  simpa only [v,max_eq_left ht.le] using hd t

end Stability.Radial.Law
