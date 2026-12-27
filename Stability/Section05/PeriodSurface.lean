import Stability.Section05.PeriodContour

/-! # Homotopy of paths for a flat matrix-valued one-form -/
noncomputable section
namespace Stability.Period.Surface
open Filter Topology Set Pole
open scoped Matrix.Norms.Operator

abbrev Z := ℝ × ℝ
abbrev Lin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Z →L[ℝ] E
abbrev Form := Z → Lin M

structure FlatForm (A : Form) : Prop where
  smooth : ∀ z ≠ 0, ContDiffAt ℝ 1 A z
  flat : ∀ z ≠ 0, ∀ u v : Z,
    fderiv ℝ A z u v - fderiv ℝ A z v u = A z u * A z v - A z v * A z u

structure Path where
  p : ℝ → Z
  v : ℝ → Z
  hd : ∀ t, HasDerivAt p (v t) t
  hv : Continuous v

theorem Path.hp (P : Path) : Continuous P.p :=
  continuous_iff_continuousAt.mpr (fun t => (P.hd t).continuousAt)

def lerp (x y : Z) (s : ℝ) : Z := (1-s) • x + s • y

theorem lerp_deriv (x y : Z) (s : ℝ) : HasDerivAt (lerp x y) (y-x) s := by
  convert! (((hasDerivAt_id' s).const_sub 1).smul_const x).add ((hasDerivAt_id' s).smul_const y) using 1
  module

def position (P Q : Path) (s t : ℝ) := lerp (P.p t) (Q.p t) s
def velocity (P Q : Path) (s t : ℝ) := lerp (P.v t) (Q.v t) s
def pull (A : Form) (P : Path) (t : ℝ) := A (P.p t) (P.v t)
def field (A : Form) (P Q : Path) (s t : ℝ) :=
  A (position P Q s t) (velocity P Q s t)
def edge (A : Form) (x y : Z) (s : ℝ) := A (lerp x y s) (y-x)
def Safe (P Q : Path) := ∀ s ∈ Picard.I, ∀ t ∈ Picard.I, position P Q s t ≠ 0

theorem edge_cont {A : Form} (h : FlatForm A) {P Q : Path} (hn : Safe P Q)
    {t : ℝ} (ht : t ∈ Picard.I) : ContinuousOn (edge A (P.p t) (Q.p t)) Picard.I := by
  intro s hs
  exact (((h.smooth _ (hn s hs t ht)).continuousAt.comp
    (f := lerp (P.p t) (Q.p t)) (lerp_deriv _ _ s).continuousAt).clm_apply
    continuousAt_const).continuousWithinAt

theorem field_zero (A : Form) (P Q : Path) : field A P Q 0 = pull A P := by
  funext t
  simp [field,position,velocity,lerp,pull]

theorem field_one (A : Form) (P Q : Path) : field A P Q 1 = pull A Q := by
  funext t
  simp [field,position,velocity,lerp,pull]

def varied (A : Form) (P Q : Path) (s t : ℝ) :=
  fderiv ℝ A (position P Q s t) (Q.p t-P.p t) (velocity P Q s t) +
    A (position P Q s t) (Q.v t-P.v t)

variable {A : Form} {P Q : Path} {s : ℝ}

theorem joint (h : FlatForm A) (hn : ∀ t ∈ Picard.I, position P Q s t ≠ 0) :
    Variation.Joint (field A P Q) s ∧ Variation.Joint (varied A P Q) s := by
  have hp := P.hp
  have hq := Q.hp
  have hv := P.hv
  have hw := Q.hv
  have hZ : Continuous (fun x : ℝ × ℝ => position P Q x.1 x.2) := by unfold position lerp; fun_prop
  have hT : Continuous (fun x : ℝ × ℝ => velocity P Q x.1 x.2) := by unfold velocity lerp; fun_prop
  have hA (t) (ht : t ∈ Picard.I) :
      ContinuousAt (fun x : ℝ × ℝ => A (position P Q x.1 x.2)) (s,t) :=
    (h.smooth _ (hn _ ht)).continuousAt.comp (x := (s,t))
      (f := fun x : ℝ × ℝ => position P Q x.1 x.2) hZ.continuousAt
  refine ⟨fun t ht => (hA _ ht).clm_apply hT.continuousAt,?_⟩
  intro t ht
  have hD : ContinuousAt (fun x : ℝ × ℝ => fderiv ℝ A (position P Q x.1 x.2)) (s,t) :=
    ((h.smooth _ (hn _ ht)).continuousAt_fderiv one_ne_zero).comp (x := (s,t))
      (f := fun x : ℝ × ℝ => position P Q x.1 x.2) hZ.continuousAt
  have hS : Continuous (fun x : ℝ × ℝ => Q.p x.2 - P.p x.2) := by fun_prop
  have hK : Continuous (fun x : ℝ × ℝ => Q.v x.2 - P.v x.2) := by fun_prop
  exact ((hD.clm_apply hS.continuousAt).clm_apply hT.continuousAt).add
    ((hA _ ht).clm_apply hK.continuousAt)

theorem time_deriv (h : FlatForm A) {t : ℝ} (hn : position P Q s t ≠ 0) :
    let B := fun t => edge A (P.p t) (Q.p t) s
    HasDerivAt B (varied A P Q s t + field A P Q s t * B t - B t * field A P Q s t) t := by
  have hd : HasDerivAt (position P Q s) (velocity P Q s t) t :=
    ((P.hd t).const_smul (1-s)).add ((Q.hd t).const_smul s)
  have ha := ((h.smooth _ hn).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd
  dsimp only
  convert! ha.clm_apply ((Q.hd t).sub (P.hd t)) using 1
  have hh := h.flat _ hn (velocity P Q s t) (Q.p t-P.p t)
  simp only [Function.comp_apply,Pi.sub_apply]
  unfold field varied
  change _ + _ + A (position P Q s t) _ * A (position P Q s t) _ -
    A (position P Q s t) _ * A (position P Q s t) _ = _
  rw [add_sub_assoc,← hh]
  abel

theorem deformation (h : FlatForm A) (hn : Safe P Q) :
    linked (fun s => mon (field A P Q s)) (edge A (P.p 0) (Q.p 0)) (edge A (P.p 1) (Q.p 1)) := by
  intro s hs
  have he : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, position P Q r t ≠ 0 := by
    apply Variation.tube
    intro t ht
    have hp := P.hp
    have hq := Q.hp
    have hZ : Continuous (fun x : ℝ × ℝ => position P Q x.1 x.2) := by unfold position lerp; fun_prop
    exact (hZ.continuousAt (x := (s,t))).eventually_ne (hn s hs t ht)
  have hu : ∀ᶠ r in 𝓝 s, Parallel (field A P Q r) (fundamental (field A P Q r)) := by
    filter_upwards [he] with r hr
    exact fundamental_solves (fun t ht => ((joint h hr).1.time ht).continuousWithinAt)
  have ha : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I,
      HasDerivAt (fun b => field A P Q b t) (varied A P Q r t) r := by
    filter_upwards [he] with r hr t ht
    exact (((h.smooth _ (hr t ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      r (lerp_deriv (P.p t) (Q.p t) r)).clm_apply (lerp_deriv (P.v t) (Q.v t) r)
  obtain ⟨hc,hd⟩ := joint h (hn s hs)
  exact Parallel.variation_of_flat (U := fun r => fundamental (field A P Q r))
    (S := fun t => edge A (P.p t) (Q.p t) s)
    hc hd ha hu (fun t ht => time_deriv h (hn s hs t ht))

end Stability.Period.Surface
