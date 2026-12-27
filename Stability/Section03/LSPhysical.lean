import Stability.Section03.LSRationalPulse

/-! Four polynomial coordinates with a common positive change of time.
The multiplier is independent of the degree adjustment ℓ. -/
noncomputable section
namespace Stability.Pulses.Word
open Real Stability.Pulses.Lie Coordinate

structure Common (U V W : Chart → ℝ) where
  Q : Formula
  A : Formula
  B : Formula
  C : Formula
  pos : ∀ r : Chart, 0 < value r.pt Q
  first : ∀ r : Chart, value r.pt A = U r * value r.pt Q
  second : ∀ r : Chart, value r.pt B = V r * value r.pt Q
  third : ∀ r : Chart, value r.pt C = W r * value r.pt Q

theorem common {U V W : Chart → ℝ} (hU : Fraction U) (hV : Fraction V) (hW : Fraction W) :
    Nonempty (Common U V W) := by
  obtain ⟨A,Q,h⟩ := hU
  obtain ⟨B,R,g⟩ := hV
  obtain ⟨C,S,k⟩ := hW
  refine ⟨⟨Q*R*S,A*R*S,Q*B*S,Q*R*C,fun r => ?_,fun r => ?_,fun r => ?_,fun r => ?_⟩⟩
  · simp only [map_mul]
    exact mul_pos (mul_pos (h r).1 (g r).1) (k r).1
  all_goals simp only [map_mul,(h r).2,(g r).2,(k r).2]; ring

def radialPart (w : List Letter) (H N : ℕ) (r : Chart) :=
  (angular w H N r).1 / (2*r.x.1)
def phasePart (w : List Letter) (H N : ℕ) (r : Chart) :=
  (angular w H N r).2 / 2
def damping (P : ℕ) (r : Chart) :=
  ((r.t:ℝ)^P)⁻¹ * (1+r.x.1)^3 / (2*r.x.1)

theorem coefficients (w : List Letter) (H N P : ℕ) :
    Nonempty (Common (radialPart w H N) (phasePart w H N) (damping P)) := by
  obtain ⟨hu,hv⟩ := Fraction.angular_rat w H N
  have hden := Fraction.two.mul Fraction.radius
  have hpos (r : Chart) : 0 < 2*r.x.1 := mul_pos two_pos r.pos
  have hpow := (Fraction.clock.pow P).inv (fun r => pow_pos r.t.property _)
  exact common (hu.div hden hpos) (hv.div Fraction.two (fun _ => two_pos))
    ((hpow.mul ((Fraction.one.add Fraction.radius).pow 3)).div hden hpos)

def mask : Formula :=
  ((.X z₁)^2 + (.X z₂)^2) * ((.X w₁)^2 + (.X w₂)^2)

@[simp] theorem val_mask (p : Point) : value p mask = zSq p * wSq p := by
  simp [mask,zSq,wSq]

def chi (ℓ : ℕ) (p : Point) := (1+p z₁)^ℓ

def boost (ℓ : ℕ) : Formula := (1+.X z₁)^ℓ
@[simp] theorem val_boost (p : Point) (ℓ : ℕ) : value p (boost ℓ) = chi ℓ p := by
  simp [boost,chi]

structure Four where
  a : Formula
  b : Formula
  u : Formula
  v : Formula

def Four.read (F : Four) (p : Point) : State × State :=
  ((value p F.a,value p F.b),(value p F.u,value p F.v))

variable {U V W : Chart → ℝ} (g : Common U V W)

def Common.cleared (ℓ : ℕ) : Four :=
  let z := boost ℓ * g.Q * MvPolynomial.C (1/2 : ℚ)
  let a := boost ℓ * g.A - g.C
  let b := boost ℓ * g.B
  ⟨mask * (-z * .X z₂),mask * (z * .X z₁),
    mask * (a * .X w₁ - b * .X w₂),mask * (a * .X w₂ + b * .X w₁)⟩

theorem Common.on_planes (ℓ : ℕ) (p : Point) (h : zSq p = 0 ∨ wSq p = 0) :
    (g.cleared ℓ).read p = 0 := by
  rcases h with h|h <;> simp [cleared,Four.read,h]

def velocity (U V W : Chart → ℝ) (ℓ : ℕ) (r : Chart) : State × State :=
  let a := chi ℓ r.pt * U r - W r
  let b := chi ℓ r.pt * V r
  ((-(chi ℓ r.pt/2)*r.pt z₂,(chi ℓ r.pt/2)*r.pt z₁),
    (a*r.pt w₁-b*r.pt w₂,a*r.pt w₂+b*r.pt w₁))

theorem Common.multiplier (r : Chart) : 0 < value r.pt (mask*g.Q) := by
  rw [map_mul,val_mask]
  exact mul_pos (mul_pos (Fraction.Zpos r) (Fraction.Wpos r)) (g.pos r)

theorem Common.off_planes (ℓ : ℕ) (r : Chart) :
    (g.cleared ℓ).read r.pt = value r.pt (mask*g.Q) • velocity U V W ℓ r := by
  ext <;> simp [cleared,Four.read,velocity,g.first,g.second,g.third] <;> ring

theorem physical_field (w : List Letter) (H N P : ℕ) :
    ∃ (D : Formula) (F : ℕ → Four), (∀ r : Chart, 0 < value r.pt D) ∧
      (∀ ℓ p, zSq p = 0 ∨ wSq p = 0 → (F ℓ).read p = 0) ∧
      ∀ ℓ (r : Chart), (F ℓ).read r.pt = value r.pt D •
        velocity (radialPart w H N) (phasePart w H N) (damping P) ℓ r := by
  obtain ⟨g⟩ := coefficients w H N P
  exact ⟨mask*g.Q,g.cleared,g.multiplier,g.on_planes,g.off_planes⟩

end Stability.Pulses.Word
