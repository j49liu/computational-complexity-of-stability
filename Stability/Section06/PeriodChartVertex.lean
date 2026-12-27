import Stability.Section06.PeriodChartNetwork

/-! # Coordinates and conservation on a straight piece -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Filter Topology

/-- A straight box or the idle success disk has a frame. The two
scale factors can differ. The translation is specified by the code
at the point of interest. -/
theorem straight_frame {a : Actions} {p : U → Z} {X Y : U → ℝ} {x : U}
    {l r k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (h : ∀ᶠ y in 𝓝 x, p y = p x ∧
      (X y,Y y) = a.code (l + (y 1-x 1)/k₁) (r + (y 0-x 0)/k₂)) :
    Frame a p X Y x vertical := by
  let v : U := ![0,0,1]
  let w : U := ![k₂,0,0]
  let z : U := ![0,k₁,0]
  have hd (q : U) : HasDerivAt (fun t : ℝ => x + t • q) q 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add x
  have he (q : U) := (hd q).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (x + (0:ℝ) • q), p y = p x ∧
      (X y,Y y) = a.code (l + (y 1-x 1)/k₁) (r + (y 0-x 0)/k₂) from by simpa using h)
  refine ⟨v,w,z,[],l,r,?_,one_pos,rfl,rfl,by simp,?_,?_⟩
  · let M : Matrix (Fin 3) (Fin 3) ℝ := ![v,w,z]
    change 0 < M.det
    rw [Matrix.det_fin_three]
    simpa [M,v,w,z] using mul_pos h₂ h₁
  · refine ⟨_,by simp,hd w,?_⟩
    filter_upwards [he w] with t ht
    refine ⟨ht.1,?_⟩
    rw [Law.Piecewise,ht.2]
    simp [w,h₂.ne']
  · refine ⟨_,by simp,hd z,?_⟩
    filter_upwards [he z] with t ht
    refine ⟨ht.1,?_⟩
    rw [Law.Piecewise,ht.2]
    simp [z,h₁.ne']

theorem smooth_orbit {γ : ℝ → U} {m : ℝ → ℝ} {H : Fin 3 → Poly} {S : Set ℝ}
    (hs : IsOpen S) (hm : ContDiffOn ℝ 1 m S)
    (hγ : ∀ t ∈ S, HasDerivAt γ (m t • eval H (γ t)) t) :
    ContDiffOn ℝ 2 γ S := by
  have h (t) (ht : t ∈ S) := (hγ t ht).differentiableAt
  have hE : ContDiff ℝ 1 (eval H) :=
    contDiff_pi.mpr fun i => contDiff_iff_contDiffAt.mpr fun x => read_smooth (H i) x
  have hd : DifferentiableOn ℝ γ S := fun t ht => (h _ ht).differentiableWithinAt
  have he : EqOn (deriv γ) (fun t => m t • eval H (γ t)) S := fun t ht => (hγ _ ht).deriv
  have hc : ContDiffOn ℝ 1 γ S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hd,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (hm.continuousOn.smul (hE.continuous.comp_continuousOn hd.continuousOn)).congr he
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨hd,by simp,(hm.smul (hE.comp_contDiffOn hc)).congr he⟩


/-- The physical path may pause or reverse. The reference orbit
only needs to exist on an open interval containing its clock range. -/
theorem Realized.vertex_clock {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    (n : Realized d K T L) {z : Z} (hz : Negative z) :
    ∃ δ > 0, ∀ (γ : ℝ → U) (σ : ℝ → ℝ) (I : Set ℝ) (s t : ℝ),
      IsOpen I → (∀ r ∈ I, HasDerivAt γ (eval n.G (γ r)) r) → ContinuousOn σ (uIcc s t) →
      (∀ r ∈ uIcc s t, σ r ∈ I ∧ γ (σ r) ∈ n.V ∧ dist (n.F (γ (σ r))) z < δ) →
      ∀ (a : Actions) (u v : ℝ × ℝ),
        n.Vertex a z (γ (σ s)) u → n.Vertex a z (γ (σ t)) v → u = v := by
  obtain ⟨δ,hδ,h⟩ := n.vertex_conserved hz
  refine ⟨δ,hδ,fun γ σ I s t hi hg hσ hx a u v hu hv => ?_⟩
  let f := fun r : ℝ => σ s + r * (σ t - σ s)
  have hf (r) (hr : r ∈ Law.segment) : f r ∈ I ∧ γ (f r) ∈ n.V ∧
      dist (n.F (γ (f r))) z < δ := by
    have hm : f r ∈ uIcc (σ s) (σ t) := by
      rw [← segment_eq_uIcc]
      exact ⟨1-r,r,sub_nonneg.mpr hr.2,hr.1,sub_add_cancel 1 r,by
        simp only [smul_eq_mul,f]; ring⟩
    obtain ⟨x,hx',he⟩ := intermediate_value_uIcc hσ hm
    rw [← he]
    exact hx x hx'
  have hc := smooth_orbit (m:=fun _ => 1) (H:=n.G) (γ:=γ) hi contDiffOn_const
    (by simpa only [one_smul] using hg)
  refine h (γ ∘ f) (fun _ => σ t - σ s) (fun r hr => (hf r hr).2.1)
    (fun r hr => (hf r hr).2.2)
    (fun r hr => (hc.contDiffAt (hi.mem_nhds (hf r hr).1)).comp (f:=f) r
      (by unfold f; fun_prop)) ?_ a u v ?_ ?_
  · intro r hr
    apply (hg (f r) (hf r hr).1).scomp
    simpa only [one_mul] using
      (((hasDerivAt_id' r).mul_const (σ t - σ s)).const_add (σ s))
  · simpa [f] using hu
  · simpa [f] using hv

end Stability.Period.Routing.Chart
