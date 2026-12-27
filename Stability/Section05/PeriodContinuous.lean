import Stability.Section06.PeriodChartConnectors

/-! # Continuous deformations of piecewise smooth paths

The time slices at the start and end are C² on each closed piece.
The deformation need only be continuous. Its seams move continuously
and need not have any prescribed derivatives. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set Pull Pull.Param
namespace ContinuousStrip

structure Rectangle (F : Sq → Z) : Prop where
  cont : ContinuousOn F (Picard.I ×ˢ Picard.I)
  valid : ∀ z ∈ Picard.I ×ˢ Picard.I, OnCurves (F z) ∧ F z ∈ Surface
  first : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 (fun t => F (0,t)) t
  last : ∀ t ∈ Picard.I, ContDiffAt ℝ 2 (fun t => F (1,t)) t

def edge (F : Sq → Z) (t s : ℝ) := F (s,t)
def row (F : Sq → Z) (s : ℝ) := coords (fun t => F (s,t))

structure Seam (p : ℝ → Z) (δ : ℝ) (a : ℝ → Z) : Prop where
  smooth : ContDiff ℝ 2 a
  zero : a 0 = p 0
  one : a 1 = p 1
  near : ∀ s ∈ Picard.I, dist (a s) (p s) ≤ δ

def project (a : ℝ → Z) : Param ℝ := coords (restore ∘ a)

variable {F H : Sq → Z} {a b : ℝ → Z} {δ : ℝ}
theorem zero : (0:ℝ) ∈ Picard.I := left_mem_Icc.mpr zero_le_one
theorem one : (1:ℝ) ∈ Picard.I := right_mem_Icc.mpr zero_le_one

theorem Rectangle.ends (h : Rectangle F) :
    (row F 0).path ∧ (row F 1).path := by
  constructor
  · intro t ht
    obtain ⟨hc,hs⟩ := h.valid (0,t) ⟨zero,ht⟩
    exact (coords_valid (h.first t ht) hc hs).weaken (by norm_num)
  · intro t ht
    obtain ⟨hc,hs⟩ := h.valid (1,t) ⟨one,ht⟩
    exact (coords_valid (h.last t ht) hc hs).weaken (by norm_num)

theorem same {p q : ℝ → Z} (h : EqOn p q Picard.I) : Same (coords p) (coords q) := by
  constructor <;> intro t ht <;> simp [coords,h ht]

theorem Rectangle.ribbon (h : Rectangle F) (ha : Seam (edge F 0) δ a) (hb : Seam (edge F 1) δ b)
    (hd : ∀ z ∈ Picard.I ×ˢ Picard.I, ContDiffAt ℝ 2 H z ∧ H z ∈ Domain)
    (he : ∀ t ∈ Picard.I, H (0,t) = F (0,t) ∧ H (1,t) = F (1,t))
    (hs : ∀ s ∈ Picard.I, H (s,0) = a s ∧ H (s,1) = b s) :
    Ribbon [project a] [project b] [row F 0] [row F 1] := by
  let G := coords (fun z : Sq => restore (H z.swap))
  have hg : G.strip := by
    rintro ⟨s,t⟩ ⟨hu,hv⟩
    obtain ⟨hr,hD⟩ := hd (t,s) ⟨hv,hu⟩
    exact coords_valid (((restore_smooth hD).comp (t,s) hr).comp (s,t)
      (f:=fun z : Sq => (z.2,z.1)) (by fun_prop)) (restore_curves hD) hD.1
  have valid {p : ℝ → Z} (hp : ContDiff ℝ 2 p) {t : ℝ} (ht : t ∈ Picard.I)
      (eq : ∀ s ∈ Picard.I, H (s,t) = p s) : (project p).path := by
    intro s hu
    have hx : p s ∈ Domain := (eq s hu) ▸ (hd (s,t) ⟨hu,ht⟩).2
    exact (coords_valid ((restore_smooth hx).comp s hp.contDiffAt)
      (restore_curves hx) hx.1).weaken (by norm_num)
  refine (Ribbon.one (.one hg)).deform
    (.grid (.equal (hg.slice zero) (valid ha.smooth zero (fun s ht => (hs s ht).1)) ?_))
    (.grid (.equal (hg.slice one) (valid hb.smooth one (fun s ht => (hs s ht).2)) ?_))
    (.grid (.equal (hg.track zero) h.ends.1 ?_))
    (.grid (.equal (hg.track one) h.ends.2 ?_))
  · exact same (p := fun s => restore (H (s,0))) (q := restore ∘ a)
      fun s ht => congrArg restore (hs s ht).1
  · exact same (p := fun s => restore (H (s,1))) (q := restore ∘ b)
      fun s ht => congrArg restore (hs s ht).2
  · exact same (p := fun t => restore (H (0,t))) (q := fun t => F (0,t))
      fun t ht => (congrArg restore (he t ht).1).trans (restore_fixed (h.valid _ ⟨zero,ht⟩).1)
  · exact same (p := fun t => restore (H (1,t))) (q := fun t => F (1,t))
      fun t ht => (congrArg restore (he t ht).2).trans (restore_fixed (h.valid _ ⟨one,ht⟩).1)

theorem Rectangle.margin (h : Rectangle F) :
    ∃ δ > 0, ∀ z ∈ Picard.I ×ˢ Picard.I, ∀ w, dist w (F z) ≤ 11*δ → w ∈ Domain := by
  have hc : IsCompact (Picard.I ×ˢ Picard.I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε,he,hd⟩ := (hc.image_of_continuousOn h.cont).exists_thickening_subset_open
    domain_open (image_subset_iff.mpr fun x hx => domain_mem (h.valid _ hx).1 (h.valid _ hx).2)
  exact ⟨ε/12,by positivity,fun z hz w hw => hd (Metric.mem_thickening_iff.mpr
    ⟨F z,mem_image_of_mem F hz,by linarith⟩)⟩

theorem Seam.mono {p : ℝ → Z} {ε : ℝ} (h : Seam p δ a) (he : δ ≤ ε) : Seam p ε a :=
  ⟨h.smooth,h.zero,h.one,fun s hs => (h.near s hs).trans he⟩

/-- Cut the continuous homotopy only at the joints of the two given
piecewise smooth paths. Each internal edge is shared as a function
of the deformation parameter. -/
inductive Film : (ℝ → Z) → (ℝ → Z) → List (Param ℝ) → List (Param ℝ) → Prop where
  | single {G : Sq → Z} : Rectangle G → Film (edge G 0) (edge G 1) [row G 0] [row G 1]
  | join {p q r A B C D} : Film p q A B → Film q r C D → Film p r (A ++ C) (B ++ D)

variable {p q : ℝ → Z} {L K : List (Param ℝ)}

theorem Film.boundary (h : Film p q L K) : ContinuousOn p Picard.I ∧ ContinuousOn q Picard.I := by
  induction h with
  | @single G h =>
    have he (t : ℝ) (ht : t ∈ Picard.I) : ContinuousOn (edge G t) Picard.I :=
      h.cont.comp (f:=fun s => (s,t)) (by fun_prop) fun _ hs => ⟨hs,ht⟩
    exact ⟨he 0 zero,he 1 one⟩
  | join _ _ h₁ h₂ => exact ⟨h₁.1,h₂.2⟩

theorem Film.paths (h : Film p q L K) : (∀ l ∈ L, l.path) ∧ ∀ k ∈ K, k.path := by
  induction h with
  | single h => simpa using h.ends
  | join _ _ h₁ h₂ => exact ⟨fun x hx => (List.mem_append.mp hx).elim (h₁.1 x) (h₂.1 x),
      fun x hx => (List.mem_append.mp hx).elim (h₁.2 x) (h₂.2 x)⟩

theorem stationary (z : Z) (u : ℝ × ℝ) : travel [project (fun _ => z)] u u := by
  refine ⟨u,⟨fun _ => u.1,fun _ => u.2,rfl,rfl,?_⟩,rfl⟩
  intro t _
  dsimp only [project,coords,Function.comp_apply]
  simp [Law.row₁,Law.row₂,Law.lin₁,Law.lin₂,Param.law,Pull.m,Pull.a,Pull.b,Pull.h,Pull.P,Pull.Q,
    Extension.first,Extension.second,Extension.H,Extension.beta,D_const,hasDerivAt_const]

end ContinuousStrip
end Stability.Period.Routing.Chart
