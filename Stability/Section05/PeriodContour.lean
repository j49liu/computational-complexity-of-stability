import Stability.Section05.PeriodAnalytic

/-! # Transport of complex paths under a straight-line deformation

The endpoint formula includes moving endpoints. Along consecutive
pieces the terms coming from their common vertex cancel. -/
noncomputable section
namespace Stability.Period.Pole
open Filter Topology Set
open scoped Matrix.Norms.Operator

def fundamental (A : ℝ → M) : ℝ → M := by
  classical
  exact if h : ContinuousOn A Picard.I then (parallel_exists h).choose else 0

theorem fundamental_solves {A : ℝ → M} (h : ContinuousOn A Picard.I) :
    Parallel A (fundamental A) := by
  simp only [fundamental,h,↓reduceDIte]
  exact (parallel_exists h).choose_spec

/-- Endpoint matrix of the parameter-dependent linear equation. -/
def mon (A : ℝ → M) := fundamental A 1

theorem mon_eq {A U : ℝ → M} (h : ContinuousOn A Picard.I) (hu : Parallel A U) :
    mon A = U 1 :=
  (fundamental_solves h).unique hu h (right_mem_Icc.mpr zero_le_one)

theorem mon_zero : mon (fun _ => 0) = 1 := by
  apply mon_eq (U := fun _ => 1) continuousOn_const
  exact ⟨rfl,fun t _ => by simpa using hasDerivAt_const t (1 : M)⟩

def linked (U B C : ℝ → M) : Prop :=
  ∀ s ∈ Picard.I, HasDerivAt U (C s * U s - U s * B s) s

theorem linked.comp {U V B C D : ℝ → M} (hv : linked V C D) (hu : linked U B C) :
    linked (fun s => V s * U s) B D := by
  intro s hs
  convert! (hv s hs).mul (hu s hs) using 1
  noncomm_ring

theorem linked.fixed {U : ℝ → M} (h : linked U (fun _ => 0) (fun _ => 0)) :
    U 0 = U 1 := by
  apply Angle.endpoints zero_le_one
  intro t ht
  have hu := h t ht
  rw [zero_mul,mul_zero,sub_zero] at hu
  exact hu

theorem linked.closed {U B : ℝ → M} (h : linked U B B) (hc : ContinuousOn B Picard.I) :
    ∃ P Q : M, P * Q = 1 ∧ U 1 = Q * U 0 * P := commutator_conjugate hc h

def blend (p q : ℂ) (s : ℝ) : ℂ := (1-s)*p + s*q

theorem blend_deriv (p q : ℂ) (s : ℝ) : HasDerivAt (blend p q) (q-p) s := by
  have h := (hasDerivAt_id' s).ofReal_comp
  convert! ((h.const_sub 1).mul_const p).add (h.mul_const q) using 1
  push_cast
  ring

def pull (p v : ℝ → ℂ) (t : ℝ) : M := v t • coefficient (p t)

def interpolate (p v q w : ℝ → ℂ) (s t : ℝ) : M :=
  blend (v t) (w t) s • coefficient (blend (p t) (q t) s)

def edge (p q : ℂ) (s : ℝ) := (q-p) • coefficient (blend p q s)

theorem edge_self (p : ℂ) : edge p p = fun _ => 0 := by
  funext s
  simp [edge]

theorem interpolate_zero (p v q w : ℝ → ℂ) :
    interpolate p v q w 0 = pull p v := by funext t; simp [interpolate,pull,blend]

theorem interpolate_one (p v q w : ℝ → ℂ) :
    interpolate p v q w 1 = pull q w := by funext t; simp [interpolate,pull,blend]

variable {p v q w : ℝ → ℂ}

structure Arc (p v : ℝ → ℂ) : Prop where
  deriv : ∀ t : ℝ, HasDerivAt p (v t) t
  cont : Continuous v

theorem Arc.path (h : Arc p v) : Continuous p :=
  continuous_iff_continuousAt.mpr (fun t => (h.deriv t).continuousAt)

theorem Arc.pull (h : Arc p v) (hn : ∀ t ∈ Picard.I, 1 + p t ^ 2 ≠ 0) :
    ContinuousOn (Pole.pull p v) Picard.I := by
  intro t ht
  exact (h.cont.continuousAt.smul ((coefficient_analytic (hn t ht)).continuousAt.comp
    (f := p) h.path.continuousAt)).continuousWithinAt

def interpolateWith (N : ℂ → M) (p v q w : ℝ → ℂ) (s t : ℝ) : M :=
  blend (v t) (w t) s • N (blend (p t) (q t) s)

def edgeWith (N : ℂ → M) (p q : ℂ) (s : ℝ) := (q-p) • N (blend p q s)

set_option maxHeartbeats 900000 in
theorem Arc.linked_general (N : ℂ → M) (hp : Arc p v) (hq : Arc q w)
    (hn : ∀ s ∈ Picard.I, ∀ t ∈ Picard.I, AnalyticAt ℂ N (blend (p t) (q t) s)) :
    linked (fun s => mon (interpolateWith N p v q w s)) (edgeWith N (p 0) (q 0)) (edgeWith N (p 1) (q 1)) := by
  intro s hs
  let Z := fun r t => blend (p t) (q t) r
  let T := fun r t => blend (v t) (w t) r
  let S := fun t => q t - p t
  let D := fun r t => T r t • (S t • _root_.deriv N (Z r t)) +
    (w t-v t) • N (Z r t)
  let A := interpolateWith N p v q w
  let B := fun t => S t • N (Z s t)
  have hZ : Continuous (fun x : ℝ × ℝ => Z x.1 x.2) := by
    have h := hp.path
    have k := hq.path
    unfold Z blend
    fun_prop
  have hT : Continuous (fun x : ℝ × ℝ => T x.1 x.2) := by
    have h := hp.cont
    have k := hq.cont
    unfold T blend
    fun_prop
  have hS : Continuous S := hq.path.sub hp.path
  have hN : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, AnalyticAt ℂ N (Z r t) := by
    apply Variation.tube
    intro t ht
    exact (show ContinuousAt (fun x : ℝ × ℝ => Z x.1 x.2) (s,t) from hZ.continuousAt).eventually
      (hn s hs t ht).eventually_analyticAt
  have hc {r t : ℝ} (h : AnalyticAt ℂ N (Z r t)) :
      ContinuousAt (fun x : ℝ × ℝ => N (Z x.1 x.2)) (r,t) :=
    (h).continuousAt.comp (x := (r,t)) (f := fun x : ℝ × ℝ => Z x.1 x.2)
      hZ.continuousAt
  have hA {r} (h : ∀ t ∈ Picard.I, AnalyticAt ℂ N (Z r t)) : Variation.Joint A r :=
    fun _ ht => hT.continuousAt.smul (hc (h _ ht))
  have hD : Variation.Joint D s := by
    intro t ht
    have hd : ContinuousAt (fun x : ℝ × ℝ => _root_.deriv N (Z x.1 x.2)) (s,t) :=
      ((hn s hs t ht)).deriv.continuousAt.comp
        (x := (s,t)) (f := fun x : ℝ × ℝ => Z x.1 x.2) hZ.continuousAt
    have hs' : ContinuousAt (fun x : ℝ × ℝ => S x.2) (s,t) := (hS.comp continuous_snd).continuousAt
    exact (hT.continuousAt.smul (hs'.smul hd)).add
      (((hq.cont.sub hp.cont).comp continuous_snd).continuousAt.smul (hc (hn s hs t ht)))
  have hA' : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, HasDerivAt (fun b => A b t) (D r t) r := by
    filter_upwards [hN] with r h t ht
    have hd := ((h t ht)).differentiableAt.hasDerivAt.scomp
      r (blend_deriv (p t) (q t) r)
    exact (blend_deriv (v t) (w t) r).smul hd
  have hU : ∀ᶠ r in 𝓝 s, Parallel (A r) (fundamental (A r)) := by
    filter_upwards [hN] with r h
    exact fundamental_solves (fun t ht => ((hA h).time ht).continuousWithinAt)
  have hB (t) (ht : t ∈ Picard.I) :
      HasDerivAt B (D s t + A s t * B t - B t * A s t) t := by
    have hz : HasDerivAt (Z s) (T s t) t :=
      ((hp.deriv t).const_mul (1-(s:ℂ))).add ((hq.deriv t).const_mul (s:ℂ))
    have hd := ((hn s hs t ht)).differentiableAt.hasDerivAt.scomp t hz
    have h' : HasDerivAt S (w t - v t) t := (hq.deriv t).sub (hp.deriv t)
    convert! h'.smul hd using 1
    change _ + (T s t • N (Z s t)) * _ - _ * (T s t • N (Z s t)) = _
    unfold D B
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (T s t) (S t),smul_comm (T s t) (S t),add_sub_cancel_right]
    rfl
  have hh := Parallel.variation_of_flat (U := fun r => fundamental (A r)) (A := A) (D := D)
    (S := B) (hA hN.self_of_nhds) hD hA' hU hB
  exact hh

theorem Arc.interpolate_linked (hp : Arc p v) (hq : Arc q w)
    (hn : ∀ s ∈ Picard.I, ∀ t ∈ Picard.I, 1 + blend (p t) (q t) s ^ 2 ≠ 0) :
    linked (fun s => mon (interpolate p v q w s)) (edge (p 0) (q 0)) (edge (p 1) (q 1)) := by
  exact hp.linked_general coefficient hq (fun s hs t ht => coefficient_analytic (hn s hs t ht))

end Stability.Period.Pole
