import Stability.Section03.FixedDegree
import Stability.Section11.GaussianTransfer

/-! # Vanishing jets for the physical pulse

Multiplication of the common numerator and denominator by mask^k
leaves angular time unchanged away from the planes. On the physical
field it introduces k additional factors vanishing at the origin.
-/

noncomputable section
namespace Stability.Pulses.Word.Common
open Plane Pad Power Coordinate Coding
open scoped ContDiff

variable {U V W : Chart → ℝ} (g : Common U V W)

theorem mask_pos (r : Chart) : 0 < value r.pt mask := by
  rw [val_mask]
  exact mul_pos (Fraction.Zpos r) (Fraction.Wpos r)

def flat (k : ℕ) : Common U V W where
  Q := mask^k * g.Q
  A := mask^k * g.A
  B := mask^k * g.B
  C := mask^k * g.C
  pos r := by
    rw [map_mul,map_pow]
    exact mul_pos (pow_pos (mask_pos r) k) (g.pos r)
  first r := by simp only [map_mul,g.first];ring
  second r := by simp only [map_mul,g.second];ring
  third r := by simp only [map_mul,g.third];ring

theorem flat_cleared (k ℓ : ℕ) (p : Point) :
    ((g.flat k).cleared ℓ).read p = (value p mask)^k • (g.cleared ℓ).read p := by
  ext <;> simp [flat,cleared,Four.read] <;> ring

theorem flat_implements (k : ℕ) {Q : Formula} {w : List Letter} {ℓ H N : ℕ}
    (h : Implements Q (g.cleared ℓ) w ℓ H N) :
    Implements (mask^k * Q) ((g.flat k).cleared ℓ) w ℓ H N := by
  intro r
  rw [map_mul,map_pow,g.flat_cleared,(h r).2,smul_smul]
  exact ⟨mul_pos (pow_pos (mask_pos r) _) (h r).1,rfl⟩

theorem flat_arc (k : ℕ) {Q : Formula} {ℓ e : ℕ} {t : Lie.Time}
    {r : ℝ → Chart} {a b : ℝ}
    (h : Arc (mask^k * Q) ((g.flat k).cleared ℓ) ℓ e t r a b) :
    Arc Q (g.cleared ℓ) ℓ e t r a b := by
  refine ⟨h.parameter,h.time,h.clock,h.phase,fun s hs => ?_⟩
  have hd := h.ode s hs
  have hp : value (r s).pt mask ^ k ≠ 0 := (pow_pos (mask_pos _) k).ne'
  rw [g.flat_cleared,map_mul,map_pow,mul_assoc,mul_inv,smul_smul,
    mul_comm ((value (r s).pt mask ^ k)⁻¹),mul_assoc,inv_mul_cancel₀ hp,mul_one] at hd
  exact hd

theorem vanishing_power {f : Space 2 → ℝ} {G : Space 2 → Space 2}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ G) (hf₀ : f 0 = 0) (hg₀ : G 0 = 0) (k : ℕ) :
    Gaussian.ZeroJet k (fun x => f x ^ k • G x) := by
  induction k with
  | zero =>
    intro j hj
    have he : j = 0 := by omega
    rw [he]
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero]
    simp [hg₀]
  | succ k ih =>
    have h : ContDiff ℝ ∞ (fun x => f x ^ k • G x) := (hf.pow _).smul hg
    have he : (fun x => f x ^ (k+1) • G x) = fun x => f x • (f x ^ k • G x) := by
      funext x
      rw [pow_succ',mul_smul]
    rw [he]
    intro j hj
    apply norm_le_zero_iff.mp
    refine (norm_iteratedFDeriv_smul_le hf h 0 (n := j) (by simp)).trans_eq ?_
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 0
    · rw [hi,norm_iteratedFDeriv_zero,hf₀,norm_zero,mul_zero,zero_mul]
    · rw [ih (j-i) (by omega),norm_zero,mul_zero]

theorem flat_jet (k e ℓ : ℕ) {F : Space 2 → Space 2}
    (h : ∀ x, coords (F x) = ((g.flat k).cleared ℓ).read (atPoint e x)) :
    Gaussian.ZeroJet k F := by
  obtain ⟨u,_,hu⟩ := Coding.encode (g.cleared ℓ)
  let G := Poly.field 2 (u e)
  let f := fun x => value (atPoint e x) mask
  have he : F = fun x => f x ^ k • G x := by
    funext x
    apply coords_injective
    rw [h,g.flat_cleared,← (hu e).2]
    rfl
  have hg₀ : G 0 = 0 := by
    apply coords_injective
    rw [show G = Poly.field 2 (u e) from rfl,(hu e).2,g.on_planes]
    · rfl
    · exact Or.inl (by simp [zSq,atPoint])
  have hf : ContDiff ℝ ∞ f := by
    simp only [f,val_mask,zSq,wSq,atPoint]
    fun_prop
  rw [he]
  exact vanishing_power hf (Gaussian.smooth_list _) (by simp [f,zSq,atPoint]) hg₀ k

end Stability.Pulses.Word.Common
