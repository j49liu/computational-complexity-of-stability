import Stability.Section05.PeriodFilms

/-! # Gluing homotopy rectangles

The seams are identities of positions on the closed interval. Their
tangential derivatives agree by uniqueness of one-sided derivatives.
Every intermediate endpoint term therefore cancels. -/
noncomputable section
namespace Stability.Period.Pull
open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace Param

structure Same (p q : Param ℝ) : Prop where
  u : EqOn p.u q.u Picard.I
  V : EqOn p.V q.V Picard.I
  r : EqOn p.r q.r Picard.I
  y : EqOn p.y q.y Picard.I
  R : EqOn p.R q.R Picard.I
  Y : EqOn p.Y q.Y Picard.I

def Still (p : Param ℝ) :=
  ∀ t ∈ Picard.I, p.u t = p.u 0 ∧ p.V t = p.V 0 ∧ p.r t = p.r 0 ∧
    p.y t = p.y 0 ∧ p.R t = p.R 0 ∧ p.Y t = p.Y 0

variable {p q : Param ℝ} {t s : ℝ} {F : Param Sq}

theorem same_deriv {f g : ℝ → ℝ} (ht : t ∈ Picard.I)
    (h : EqOn f g Picard.I) (hf : ContDiffAt ℝ 1 f t) (hg : ContDiffAt ℝ 1 g t) :
    D 1 f t = D 1 g t := by
  unfold D
  rw [(uniqueDiffOn_Icc zero_lt_one t ht).eq
    (hf.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    ((hg.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.congr' h ht)]

theorem Same.law (h : Same p q) (hp : p.path) (hq : q.path) :
    EqOn (p.law 1) (q.law 1) Picard.I := by
  intro t ht
  have f := hp t ht
  have g := hq t ht
  simp only [Param.law,a,b,m,Pull.h,P,Q,k,h.u ht,h.V ht,h.r ht,h.y ht,h.R ht,h.Y ht,
    same_deriv ht h.u f.u g.u,same_deriv ht h.V f.V g.V,
    same_deriv ht h.r f.r g.r,same_deriv ht h.y f.y g.y,
    same_deriv ht h.R f.R g.R,same_deriv ht h.Y f.Y g.Y]

theorem Still.zero (h : Still p) (hp : p.path) (ht : t ∈ Picard.I) :
    mat (p.law 1 t) = 0 := by
  have dz {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f t)
      (he : ∀ s ∈ Picard.I, f s = f 0) : D 1 f t = 0 :=
    (same_deriv ht (g := fun _ => f 0) (fun _ hs => he _ hs) hf contDiffAt_const).trans
      (D_const _ _)
  have f := hp t ht
  have hu := dz f.u (fun _ hs => (h _ hs).1)
  have hv := dz f.V (fun _ hs => (h _ hs).2.1)
  have hr := dz f.r (fun _ hs => (h _ hs).2.2.1)
  have hy := dz f.y (fun _ hs => (h _ hs).2.2.2.1)
  have hR := dz f.R (fun _ hs => (h _ hs).2.2.2.2.1)
  have hY := dz f.Y (fun _ hs => (h _ hs).2.2.2.2.2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,law,a,b,m,Pull.h,P,Q,Extension.first,Extension.second,Extension.H,
      Extension.beta,hu,hv,hr,hy,hR,hY]

def track (F : Param Sq) (t : ℝ) := F.comp (fun s => (s,t))
def slice (F : Param Sq) (s : ℝ) := F.comp (fun t => (s,t))

theorem strip.track (h : F.strip) (ht : t ∈ Picard.I) : (F.track t).path := by
  intro s hs
  exact ((h (s,t) ⟨hs,ht⟩).weaken (by norm_num)).comp (p := fun a => (a,t)) (t := s) (by fun_prop)

theorem strip.slice (h : F.strip) (hs : s ∈ Picard.I) : (F.slice s).path := by
  intro t ht
  exact ((h (s,t) ⟨hs,ht⟩).weaken (by norm_num)).comp (by fun_prop)

theorem strip.edge (h : F.strip) (hs : s ∈ Picard.I) (ht : t ∈ Picard.I) :
    mat ((F.track t).law 1 s) = F.edge t s :=
  congrArg mat (law_comp ((h (s,t) ⟨hs,ht⟩).weaken (by norm_num)) (horizontal s t))

theorem strip.along (h : F.strip) (hs : s ∈ Picard.I) :
    EqOn ((F.slice s).law 1) (F.along s) Picard.I :=
  fun t ht => law_comp ((h (s,t) ⟨hs,ht⟩).weaken (by norm_num)) (vertical s t)

theorem strip.linked (h : F.strip) :
    Pull.linked (fun s => transport (F.along s)) (fun s => mat ((F.track 0).law 1 s))
      (fun s => mat ((F.track 1).law 1 s)) := by
  intro s hs
  dsimp only
  rw [h.edge hs (left_mem_Icc.mpr zero_le_one),h.edge hs (right_mem_Icc.mpr zero_le_one)]
  exact h.deformation s hs

/-- Consecutive strips are joined at equal positions, without matching
normal derivatives. -/
inductive Chain : List (Param Sq) → Param ℝ → Param ℝ → Prop where
  | one {F : Param Sq} : strip F → Chain [F] (F.track 0) (F.track 1)
  | cons {F : Param Sq} {L : List (Param Sq)} {p q : Param ℝ} : strip F → Same (F.track 1) p → Chain L p q →
      Chain (F :: L) (F.track 0) q

variable {L : List (Param Sq)}

theorem Chain.boundaries (h : Chain L p q) : p.path ∧ q.path := by
  induction h with
  | one hf => exact ⟨hf.track (left_mem_Icc.mpr zero_le_one),hf.track (right_mem_Icc.mpr zero_le_one)⟩
  | cons hf _ _ ih => exact ⟨hf.track (left_mem_Icc.mpr zero_le_one),ih.2⟩

theorem Chain.strips (h : Chain L p q) : ∀ F ∈ L, F.strip := by
  induction h with
  | one hf => simpa using hf
  | cons hf _ _ ih => simpa using And.intro hf ih

def laws (L : List (Param Sq)) (s : ℝ) := L.map (fun F => F.along s)

theorem Chain.deformation (h : Chain L p q) :
    linked (fun s => product (laws L s)) (fun s => mat (p.law 1 s)) (fun s => mat (q.law 1 s)) := by
  induction h with
  | one hf => simpa [laws,product] using! hf.linked
  | @cons F L p q hf he hc ih =>
    have hold : linked (fun s => transport (F.along s))
        (fun s => mat ((F.track 0).law 1 s)) (fun s => mat (p.law 1 s)) := by
      intro s hs
      dsimp only
      rw [← he.law (hf.track (right_mem_Icc.mpr zero_le_one)) hc.boundaries.1 hs]
      exact hf.linked s hs
    exact hold.comp ih

theorem Chain.regular (h : Chain L p q) (hs : s ∈ Picard.I) :
    ∀ T ∈ laws L s, Law.Regular T := by
  intro T ht
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp ht
  exact (h.strips _ hG).regular hs

theorem Chain.homotopy (h : Chain L p q) (hp : Still p) (hq : Still q) (u v : ℝ × ℝ) :
    Law.Piecewise (laws L 0) u v ↔ Law.Piecewise (laws L 1) u v := by
  have he := h.deformation.fixed (fun _ ht => hp.zero h.boundaries.1 ht)
    (fun _ ht => hq.zero h.boundaries.2 ht)
  rw [piecewise (h.regular (left_mem_Icc.mpr zero_le_one)),
    piecewise (h.regular (right_mem_Icc.mpr zero_le_one)),he]

end Param
end Stability.Period.Pull
