import Stability.Section03.LSReadout

/-! Return law on lifted, angularly parametrized arcs of a four-coordinate
polynomial family. The law is uniform in the input and all phases. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

theorem cleared_return {m : ℕ} (P : MvPolynomial (Vars m) ℤ)
    (a : Axis m → ℕ) (D J : ℕ) :
    ∃ (Q : Formula) (F : ℕ → Four) (n B M : ℕ), 0 < B ∧ 0 < M ∧
      (∀ y : Chart, 0 < value y.pt Q) ∧
      (∀ ℓ p, zSq p = 0 ∨ wSq p = 0 → (F ℓ).read p = 0) ∧
      (∃ (U V W : Chart → ℝ) (g : Common U V W), F = g.cleared) ∧
      (∃ w H N, ∀ ℓ, Implements Q (F ℓ) w ℓ H N) ∧
      ∀ ℓ, ∀ᶠ T : ℝ in atTop, ∀ ht : 0 < T, ∀ e : ℕ, (e:ℝ) ≤ T →
        (∀ s u r, Arc Q (F ℓ) ℓ e ⟨T,ht⟩ r s u → s ≤ u → u ≤ s + c →
          |(r s).x.1| + 1 ≤ T →
          |(r u).x.1 - (r s).x.1| ≤ drift n T) ∧
        (∀ r, Arc Q (F ℓ) ℓ e ⟨T,ht⟩ r 0 c → |(r 0).x.1| + 2 ≤ T →
          ‖(r c).x - (r 0).x - (T^B)⁻¹ •
            ((c^M * test P a D e T (r 0).x.1 (r 0).x.2,0) : State)‖ ≤
              (T^(B+(J+3)))⁻¹) := by
  obtain ⟨w,H,N,b,M,hH,_,hb,hM,h⟩ := clock P a D J
  obtain ⟨g⟩ := coefficients w H N (N+4)
  refine ⟨mask*g.Q,g.cleared,w.length,H*b,M,Nat.mul_pos hH hb,hM,g.multiplier,g.on_planes,
    ⟨_,_,_,g,rfl⟩,⟨w,H,N,fun ℓ y => ⟨g.multiplier y,g.off_planes ℓ y⟩⟩,fun ℓ => ?_⟩
  filter_upwards [h,boost_lower ℓ,eventually_ge_atTop (16:ℝ)] with T hc hχ h₁
  intro ht e he
  have hi : Implements (mask*g.Q) (g.cleared ℓ) w ℓ H N :=
    fun y => ⟨g.multiplier y,g.off_planes ℓ y⟩
  obtain ⟨hs,hret⟩ := hc ht e he
  constructor
  · intro s u r hr hsu hu hr'
    obtain ⟨v,d,hv⟩ := hr.trajectory hi h₁
      (fun s h => hχ (r s) (congrArg Subtype.val (hr.time s h)))
    exact hs s u _ v d hv hsu hu hr'
  intro r hr hr'
  obtain ⟨v,d,hv⟩ := hr.trajectory hi h₁
    (fun s h => hχ (r s) (congrArg Subtype.val (hr.time s h)))
  exact hret _ v d hv hr'

theorem polynomial_return {m : ℕ} (P : MvPolynomial (Vars m) ℤ)
    (a : Axis m → ℕ) (D J : ℕ) :
    ∃ (Q : Formula) (F : ℕ → Four) (n B M : ℕ), 0 < B ∧ 0 < M ∧
      (∀ y : Chart, 0 < value y.pt Q) ∧
      (∀ ℓ p, zSq p = 0 ∨ wSq p = 0 → (F ℓ).read p = 0) ∧
      ∀ ℓ, ∀ᶠ T : ℝ in atTop, ∀ ht : 0 < T, ∀ e : ℕ, (e:ℝ) ≤ T →
        (∀ s u r, Arc Q (F ℓ) ℓ e ⟨T,ht⟩ r s u → s ≤ u → u ≤ s + c →
          |(r s).x.1| + 1 ≤ T →
          |(r u).x.1 - (r s).x.1| ≤ drift n T) ∧
        (∀ r, Arc Q (F ℓ) ℓ e ⟨T,ht⟩ r 0 c → |(r 0).x.1| + 2 ≤ T →
          ‖(r c).x - (r 0).x - (T^B)⁻¹ •
            ((c^M * test P a D e T (r 0).x.1 (r 0).x.2,0) : State)‖ ≤
              (T^(B+(J+3)))⁻¹) := by
  obtain ⟨Q,F,n,B,M,hB,hM,hQ,hz,_,_,h⟩ := cleared_return P a D J
  exact ⟨Q,F,n,B,M,hB,hM,hQ,hz,h⟩

end Stability.Pulses.Word
