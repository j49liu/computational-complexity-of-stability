import Stability.Section03.LSPolar

/-! Readout of the cleared polynomial field in angular time. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate

def raw (p : Point) : State × State := ((p z₁,p z₂),(p w₁,p w₂))

structure Arc (D : Formula) (F : Four) (ℓ e : ℕ) (t : Time)
    (r : ℝ → Chart) (a b : ℝ) : Prop where
  parameter : ∀ s ∈ Icc a b, (r s).e = e
  time : ∀ s ∈ Icc a b, (r s).t = t
  clock : ∀ s ∈ Icc a b, (r s).θ = s
  phase : ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun u => (r u).x.2) s
  ode : ∀ s ∈ Icc a b, HasDerivAt (fun u => raw (r u).pt)
    ((value (r s).pt D * chi ℓ (r s).pt)⁻¹ • F.read (r s).pt) s

variable {D : Formula} {F : Four} {ℓ e H N : ℕ} {t : Time}
  {r : ℝ → Chart} {a b : ℝ} {w : List Letter}

def Implements (D : Formula) (F : Four) (w : List Letter) (ℓ H N : ℕ) :=
  ∀ y : Chart, 0 < value y.pt D ∧ F.read y.pt = value y.pt D •
    velocity (radialPart w H N) (phasePart w H N) (damping (N+4)) ℓ y

theorem read_phase {s : ℝ} (hi : Implements D F w ℓ H N)
    (hp : 0 < chi ℓ (r s).pt)
    (hd : HasDerivAt (fun u => raw (r u).pt)
      ((value (r s).pt D * chi ℓ (r s).pt)⁻¹ • F.read (r s).pt) s)
    (hφ : DifferentiableAt ℝ (fun u => (r u).x.2) s) :
    HasDerivAt (fun u => (r u).x) (driven w center H N ⟨(r s).e,(r s).t,(r s).x⟩
      (r s).θ (disturbance (N+4) ℓ (r s))) s := by
  obtain ⟨hD,hF⟩ := hi (r s)
  let A := radialPart w H N (r s) - damping (N+4) (r s) / chi ℓ (r s).pt
  let B := phasePart w H N (r s)
  have hw : HasDerivAt (fun u => ((r u).pt w₁,(r u).pt w₂))
      (A*(r s).pt w₁-B*(r s).pt w₂,A*(r s).pt w₂+B*(r s).pt w₁) s := by
    rw [hF] at hd
    convert! (ContinuousLinearMap.snd ℝ State State).hasFDerivAt.comp_hasDerivAt s hd using 1
    ext <;> simp [velocity,A,B] <;> field_simp
  have h := chart_phase (r := r) (A := A) (B := B)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hw) hφ
  have hx := (r s).pos
  convert! h using 1
  ext <;> simp [A,B,radialPart,damping,phasePart,disturbance,angular,driven] <;>
    field_simp; ring

theorem continuous_drive {x : ℝ → State} {q : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    ContinuousOn (fun s => driven w center H N ⟨e,t,x s⟩ s (q s)) (Icc a b) := by
  apply (hq.prodMk continuousOn_const).add
  apply continuousOn_finsetSum
  intro i _
  apply (kernel_continuous t.property N (center i)).continuousOn.smul
  change ContinuousOn (fun s => (w.get i).speed e t ((t:ℝ)^H)⁻¹ •
    (w.get i).k.field (x s)) (Icc a b)
  cases (w.get i).k <;> simp only [Kind.field] <;> fun_prop

theorem Arc.trajectory (h : Arc D F ℓ e t r a b) (hi : Implements D F w ℓ H N)
    (ht : 16 ≤ (t:ℝ)) (hχ : ∀ s ∈ Icc a b, 1/2 ≤ chi ℓ (r s).pt) :
    ∃ v d, Trajectory w e H N t (fun s => (r s).x) v d a b := by
  let q := fun s => disturbance (N+4) ℓ (r s)
  let v := fun s => driven w center H N ⟨e,t,(r s).x⟩ s (q s)
  have hv (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt (fun u => (r u).x) (v s) s := by
    have hp : 0 < chi ℓ (r s).pt := by linarith [hχ s hs]
    have hr := read_phase hi hp (h.ode s hs) (h.phase s hs)
    rw [h.parameter s hs,h.time s hs,h.clock s hs] at hr
    exact hr
  have hx := HasDerivAt.continuousOn hv
  refine ⟨v,q,⟨continuous_drive hx ?_,hv,fun _ _ => rfl,?_⟩⟩
  · have hz : ContinuousOn (fun s => (r s).pt z₁) (Icc a b) :=
      (HasDerivAt.continuousOn h.ode).fst.fst
    have hc : ContinuousOn (fun s => chi ℓ (r s).pt) (Icc a b) :=
      (continuousOn_const.add hz).pow ℓ
    have hn : ContinuousOn (fun s => -(((t:ℝ)^(N+4))⁻¹ * (1+(r s).x.1)^3)) (Icc a b) :=
      (continuousOn_const.mul ((continuousOn_const.add hx.fst).pow 3)).neg
    apply (hn.div hc (fun s hs => by linarith [hχ s hs])).congr
    intro s hs
    simp [q,disturbance,h.time s hs]
  intro s hs hr
  have hh := perturbation_bound N ℓ (r := r s) (by rw [h.time s hs]; exact ht)
    (by rw [h.time s hs]; exact (le_abs_self _).trans hr) (hχ s hs)
  rw [h.time s hs] at hh
  exact hh

end Stability.Pulses.Word
