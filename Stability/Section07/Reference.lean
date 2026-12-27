import Stability.Section07.GraphPaths

/-! A uniform bound on the reference trajectories gives an admissible
clock budget at any chosen homogenization exponent. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)

variable {e : ℕ} {K : ℝ}

structure Reference (a : ℝ) (B : Frame e K) (M C : ℝ) (p n : ℕ) where
  v : ℝ → U
  θ : ℝ → ℝ
  path : ∀ r, HasDerivAt v (I.vector a (v r)) r
  angle : ∀ r, HasDerivAt θ (I.change a (v r)) r
  start : θ 0 ∈ Ioo 0 B.w
  success : ∀ j : ℕ, ∀ r, θ r = j * B.w → 0 < I.change a (v r) ∧
    ∀ s, 0 < s → 1 ≤ I.second a (v r) s
  compact : ∀ r, radius (embed (v r)) ≤ M
  first : ∀ r, 1 ≤ I.first a (v r)
  second : ∀ r s, 0 < s → |s / B.S.q n - 1| < B.δ/2 → 1 ≤ I.second a (v r) s
  duration : ∀ (j : ℕ) (x y : ℝ), θ x ∈ Icc (j*B.w) ((j+1:ℝ)*B.w) →
    θ y ∈ Icc (j*B.w) ((j+1:ℝ)*B.w) → y - x ≤ C * ((B.T n:ℝ)+1)^p

def reference_paths (B : Constants K) :=
  ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∃ p : ℕ, ∀ e n, ¬ Rates.Universal.U e n →
    Nonempty (I.Reference (val (Parameter.code B.m e)) (B.frame e) M C p n)

theorem budgets {B : Constants K} (h : I.reference_paths B) (l : ℕ) :
    ∃ b : Budget, ∀ e n, ¬ Rates.Universal.U e n →
      Nonempty (I.Authentic (val (Parameter.code B.m e)) (B.frame e) b l n) := by
  obtain ⟨M,C,hM,hC,p,H⟩ := h
  refine ⟨⟨(M⁻¹)^(2*l),C,p,by positivity,hC⟩,fun e n hn => ?_⟩
  obtain ⟨A⟩ := H e n hn
  refine ⟨⟨A.v,A.θ,A.path,A.angle,A.start,A.success,fun r => ?_,
    A.first,A.second,A.duration⟩⟩
  exact pow_le_pow_left₀ (inv_pos.mpr hM).le
    ((inv_le_inv₀ hM (section_pos _)).mpr (A.compact r)) _

end Inspection

namespace Probe
open Sensor

structure Realization (K : ℝ) where
  B : Constants K
  L : Probe
  D : Polynomial
  Y : Polynomial
  S : Test
  Ψ : Test
  r : ℚ
  pos : 0 < (r:ℝ)
  width : B.w = 2 * Real.pi * (r:ℝ)
  far : Signs D Y S Ψ
  disk : ∀ a, 0 < a → L.Disk D Y Ψ a
  graph : ∀ e, (L.inspect D Y S Ψ r).Graph (B.frame e) (val (Parameter.code B.m e))
    (L.marker (disk _ (Inspection.positive _ _)))
  selected : (L.inspect D Y S Ψ r).reference_paths B

def Realization.geometry {K : ℝ} (R : Realization K) :
    (R.L.inspect R.D R.Y R.S R.Ψ R.r).Geometry R.B where
  valid := R.L.valid R.far R.disk
  scale := R.pos
  width := R.width
  mark _ := R.L.marker (R.disk _ (Inspection.positive _ _))
  decode _ h e O := Inspection.forwardRead _ O _ h (Inspection.positive _ _) (R.graph e)
  executions := Inspection.budgets _ R.selected

end Probe
end Stability.Radial.Lift
