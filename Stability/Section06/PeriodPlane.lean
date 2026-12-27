import Stability.Section06.PeriodDensity

/-! # Reduction of the optional plane condition to ordinary approximation -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology
variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

def change (L : MvPolynomial ι ℚ) (w : Point ι × Data) : Data :=
  fun i => if i = .u then read L w.1 * w.2 i else w.2 i

def factor (L : MvPolynomial ι ℚ) (f : Point ι → Data) (x : Point ι) : Data :=
  fun i => if i = .u then f x i / read L x else f x i

def act (L : MvPolynomial ι ℚ) (g : Point ι → Data) (x : Point ι) := change L (x,g x)

theorem change_smooth (L : MvPolynomial ι ℚ) (w : Point ι × Data) :
    ContDiffAt ℝ 1 (change L) w := by
  apply contDiffAt_pi.mpr
  intro i
  have hd : ContDiffAt ℝ 1 (fun z : Point ι × Data => z.2 i) w :=
    (contDiffAt_pi.mp contDiffAt_snd) i
  unfold change
  split
  · exact ((read_smooth L w.1).comp w contDiffAt_fst).mul hd
  exact hd

def changeJet (L : MvPolynomial ι ℚ) (p : Point ι × Jet ι Data) : Jet ι Data :=
  (change L (p.1,p.2.1),(fderiv ℝ (change L) (p.1,p.2.1)).comp
    ((ContinuousLinearMap.id ℝ (Point ι)).prod p.2.2))

theorem changeJet_cont (L : MvPolynomial ι ℚ) (z : Point ι × Jet ι Data) :
    ContinuousAt (changeJet L) z := by
  have hh : ContinuousAt (fun p : Point ι × Jet ι Data => (p.1,p.2.1)) z := by fun_prop
  have hd : ContinuousAt (fun p : Point ι × Jet ι Data =>
      (ContinuousLinearMap.id ℝ (Point ι)).prod p.2.2) z := by
    have hh' : Continuous (fun p : Point ι × Jet ι Data => (ContinuousLinearMap.id ℝ (Point ι),p.2.2)) := by fun_prop
    exact ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Point ι) (F := Point ι) (G := Data) ℝ).continuous.comp hh').continuousAt
  have hc := change_smooth L (z.1,z.2.1)
  exact (hc.continuousAt.comp (f := fun p : Point ι × Jet ι Data => (p.1,p.2.1)) (x := z) hh).prodMk_nhds
    (((hc.continuousAt_fderiv one_ne_zero).comp (f := fun p : Point ι × Jet ι Data => (p.1,p.2.1)) (x := z) hh).clm_comp hd)

theorem changeJet_eq (L : MvPolynomial ι ℚ) {f : Point ι → Data} {x : Point ι}
    (h : ContDiffAt ℝ 1 f x) : changeJet L (x,jet f x) = jet (act L f) x := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (h.differentiableAt one_ne_zero).hasFDerivAt
  have he := ((change_smooth L (x,f x)).differentiableAt one_ne_zero).hasFDerivAt.comp x hd
  exact Prod.ext rfl he.fderiv.symm

def Dense (K : Set (Point ι)) :=
  ∀ f : Point ι → Data, (∀ x ∈ K, ContDiffAt ℝ 1 f x) →
    ∀ ε > 0, ∃ P : Coord → MvPolynomial ι ℚ, Close K ε f (polyData P)

theorem Dense.plane (hd : Dense K) (hk : IsCompact K) (L : MvPolynomial ι ℚ)
    (f : Point ι → Data) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, f w .u = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : Coord → MvPolynomial ι ℚ,
      Close K ε f (polyData P) ∧ ∀ x, read L x = 0 → read (P .u) x = 0 := by
  let g := factor L f
  have hg (x) (hx : x ∈ K) : ContDiffAt ℝ 1 g x := by
    apply contDiffAt_pi.mpr
    intro i
    have hh := contDiffAt_pi.mp (hf x hx) i
    by_cases hi : i = .u
    · subst i
      simp only [g,factor,ite_true]
      by_cases hn : read L x = 0
      · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [hz x hx hn] with w hw
        simp [hw]
      exact hh.div (read_smooth L x) hn
    simpa [g,factor,hi] using hh
  have hj : ContinuousOn (fun x => (x,jet g x)) K := by
    intro x hx
    exact (show ContinuousAt (fun x => (x,jet g x)) x from
      continuousAt_id.prodMk_nhds ((hg x hx).continuousAt.prodMk_nhds
        ((hg x hx).continuousAt_fderiv one_ne_zero))).continuousWithinAt
  obtain ⟨δ,hδ,ht⟩ := compact_transfer (A := fun _ => True) (g := changeJet L)
    (hk.image_of_continuousOn hj) (fun _ _ => Eventually.of_forall fun _ => trivial)
    (fun _ _ => changeJet_cont L _) he
  obtain ⟨P,hP⟩ := hd g hg δ hδ
  let Q := fun i => if i = Coord.u then L*P i else P i
  have hQ : polyData Q = act L (polyData P) := by
    funext x i
    by_cases hi : i = .u <;> simp [polyData,act,Q,change,hi,read]
  refine ⟨Q,?_,fun x h => by simp [Q,read] at h ⊢; exact .inl h⟩
  intro x hx
  have hh : act L g =ᶠ[𝓝 x] f := by
    have hh : ∀ᶠ w in 𝓝 x, read L w = 0 → f w .u = 0 := by
      by_cases hn : read L x = 0
      · exact (hz x hx hn).mono fun _ h _ => h
      exact ((read_smooth L x).continuousAt.eventually_ne hn).mono fun _ h h' => (h h').elim
    filter_upwards [hh] with w hw
    funext i
    by_cases hi : i = .u
    · subst i
      by_cases hn : read L w = 0
      · simp [act,change,g,factor,hn,hw hn]
      simp [act,change,g,factor,mul_div_cancel₀ _ hn]
    simp [act,change,g,factor,hi]
  have hf' : jet (act L g) x = jet f x := Prod.ext hh.self_of_nhds hh.fderiv_eq
  have hpoly : ContDiffAt ℝ 1 (polyData P) x := contDiffAt_pi.mpr fun _ => read_smooth _ _
  rw [hQ,← hf',← changeJet_eq L (hg x hx),← changeJet_eq L hpoly]
  exact (ht (x,jet g x) ⟨x,hx,rfl⟩ (x,jet (polyData P) x)
    (by rw [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨hδ,hP x hx⟩)).2

end Stability.Period.Routing

noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology
variable {ι : Type} [Fintype ι] {K S : Set (Point ι)}

/-- Constrained approximation reduced to the ordinary C¹ density theorem
and the existence of a smooth presentation of the prescribed paths. -/
theorem Presentation.rational_paths {s : Point ι → Factors} {p : Point ι → Point Output}
    (h : Presentation S p s) (hk : IsCompact K) (hs : K ⊆ S)
    (hd : Dense K) (L : MvPolynomial ι ℚ)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : Point ι → Point Output,
      (∀ i, Regular K (fun x => q x i)) ∧
      (∀ x, read L x = 0 → q x .angle = 0) ∧
      (∃ V : Set (Point ι), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, OnCurves (q x)) ∧
      Close K ε p q := by
  obtain ⟨δ,hδ,hh⟩ := h.approximation hk hs he
  have hf (x) (hx : x ∈ K) := (h.smooth x (hs hx)).smooth (h.inputs x (hs hx))
  have hn : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, free s w .u = 0 := by
    intro x hx hx'
    filter_upwards [hz x hx hx',h.opened.eventually_mem (hs hx)] with w hw hw'
    exact (h.inputs w hw').angle.symm.trans hw
  obtain ⟨P,hP,hP'⟩ := hd.plane hk L (free s) hf hn hδ
  obtain ⟨q,hq,hq',hv,hc⟩ := hh P hP
  exact ⟨q,hq,fun x hx => (hq' x).trans (hP' x hx),hv,hc⟩

end Stability.Period.Routing
