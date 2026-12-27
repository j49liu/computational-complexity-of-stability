import Stability.AppendixC.SlitPeriodic
import Stability.AppendixC.SlitExistence

/-! # A neighborhood free of nonconstant periodic orbits

All radii in the statements below are squared Euclidean radii. Physical
paths stay off the origin. The generated periodic paths have a strict
change in their first coordinate during the period. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open scoped ComplexConjugate

variable {C : ℝ} {F : ℂ → ℂ} {X : Path}

def NoPeriodicNear (C : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (X : Path) (d : ℝ), Physical C F X → 0 < d →
    (∀ t, 0 ≤ t → X.s t < r) →
    ¬ (∀ t, 0 ≤ t → X.z (t+d) = X.z t ∧ X.Y (t+d) = X.Y t ∧ X.T (t+d) = X.T t)

def DecayNear (C : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ X : Path, Physical C F X → X.s 0 < r → Tendsto X.s atTop (𝓝 0)

def label (n : ℕ) : ℝ := 1/(1+(n:ℝ))

theorem label_tends : Tendsto label atTop (𝓝 0) := by
  unfold label
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_natCast_atTop_atTop)

theorem eventually_admissible (hc : 2 < C) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Small n (label n) ∧
      2*(1+(10*label n)^2) < C*(1-label n) ∧ 4*label n^4 < r := by
  have h₁ : Tendsto (fun n => 2*(1+(10*label n)^2)) atTop (𝓝 2) := by
    simpa using (((label_tends.const_mul 10).pow 2).const_add 1).const_mul 2
  have h₂ : Tendsto (fun n => C*(1-label n)) atTop (𝓝 C) := by
    simpa using (label_tends.const_sub 1).const_mul C
  have h₃ : Tendsto (fun n => 4*label n^4) atTop (𝓝 0) := by
    simpa using (label_tends.pow 4).const_mul 4
  filter_upwards [eventually_gt_atTop 0,label_tends.eventually_lt_const
    (show (0:ℝ) < 1/1000 by norm_num),h₁.eventually_lt h₂ hc,h₃.eventually_lt_const hr]
    with n hn hq hl hb
  exact ⟨⟨Nat.cast_pos.mpr hn,rfl,hq⟩,hl,hb⟩

theorem periodic_tail (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, jump n (label n) F = 0 →
      ∃ (X : Path) (d : ℝ), Physical C F X ∧ X.p 0 = n ∧ Cycle X d ∧
        ∀ t, 0 ≤ t → X.s t < r := by
  filter_upwards [eventually_admissible hc hr] with n hn
  intro hj
  have hp : rotation n = 1 := by simpa using rotation_int (n:ℤ)
  have hex : Forward C F := Space.exists_aux (by linarith) hf
  obtain ⟨X,d,hX,he,hcycle,hb⟩ := periodic hex hn.1 hp hf hF hj ⟨by linarith,hc'⟩ hn.2.1
  exact ⟨X,d,hX,he,hcycle,fun t ht => (hb _ ht).2.trans_lt hn.2.2⟩

theorem NoPeriodicNear.eventually_ne (h : NoPeriodicNear C F)
    (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, jump n (label n) F ≠ 0 := by
  obtain ⟨r,hr,hfree⟩ := h
  filter_upwards [periodic_tail hc hc' hf hF hr] with n hn
  intro he
  obtain ⟨X,d,hX,_,hperiod,hb⟩ := hn he
  exact hfree X d hX hperiod.pos hb hperiod.repeats

theorem Physical.decay_of_aux (h : Physical C F X)
    (hc : 2 < C) (hc' : C ≤ 2+1/1000) (hf : Differentiable ℂ F)
    (hdec : ∀ A : Path, Orbit C F A → A.s 0 = X.s 0 → Tendsto A.s atTop (𝓝 0)) :
    Tendsto X.s atTop (𝓝 0) := by
  obtain ⟨A,hA,hz,hy,ht⟩ := Space.exists_aux (C := C) (by linarith) hf
    (X.z 0) (X.Y 0) (X.T 0) (h.pos 0 le_rfl)
  obtain ⟨σ,hσ,hY,_,ha⟩ := hA.physical (K := 3) (by norm_num) (by linarith) (by linarith)
  have hs : A.s 0 = X.s 0 := by simp only [Path.s,Path.L,Path.A,hz,hy,ht]
  have hu := Space.unique hf hY h
    (by simpa [Path.run,hσ] using hz)
    (by simpa [Path.run,hσ] using hy)
    (by simpa [Path.run,hσ] using ht)
  refine (ha.mpr (hdec A hA hs)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t htime
  obtain ⟨h₁,h₂,h₃⟩ := hu t htime
  simp only [Path.s,Path.L,Path.A,h₁,h₂,h₃]

theorem decay_of_eventually_ne (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z))
    (hj : ∀ᶠ n : ℕ in atTop, jump n (label n) F ≠ 0) : DecayNear C F := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hj
  refine ⟨label N^4/3,by unfold label; positivity,fun X hX hi =>
    hX.decay_of_aux hc hc' hf (fun A hA hs => ?_)⟩
  exact hA.finite_exception ⟨by linarith,hc'⟩ hf hF hr
    (N := N) (fun n hn => hN n hn.le) (by rw [hs]; exact hi.le)

theorem DecayNear.no_periodic (h : DecayNear C F) : NoPeriodicNear C F := by
  obtain ⟨r,hr,hdec⟩ := h
  refine ⟨r,hr,fun X d hX hd hb hrep => ?_⟩
  have ht := hdec X hX (hb 0 le_rfl)
  have he (n : ℕ) : X.s (n*d) = X.s 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h₁,h₂,h₃⟩ := hrep (n*d) (by positivity)
      rw [Nat.cast_succ,add_mul,one_mul,← ih]
      simp only [Path.s,Path.L,Path.A,h₁,h₂,h₃]
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)*d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  obtain ⟨n,hn⟩ := ((ht.comp h₁).eventually_lt_const (hX.pos 0 le_rfl)).exists
  exact (he n).not_lt hn

/-- The neighborhood property in Corollary C.5 on the five-dimensional
family. The contour test is exact, including the implication from an
infinite sequence of zero contour integrals to small periodic orbits. -/
theorem no_periodic_iff (hc : 2 < C) (hc' : C ≤ 2+1/1000)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) :
    (NoPeriodicNear C F ↔ ∀ᶠ n : ℕ in atTop, jump n (label n) F ≠ 0) ∧
    (NoPeriodicNear C F ↔ DecayNear C F) := by
  have h₁ := fun h => NoPeriodicNear.eventually_ne h hc hc' hf hF
  have h₂ := decay_of_eventually_ne hc hc' hf hF hr
  exact ⟨⟨h₁,fun h => (h₂ h).no_periodic⟩,⟨fun h => h₂ (h₁ h),DecayNear.no_periodic⟩⟩

end Stability.Slit
