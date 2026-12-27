import Stability.Section03.LSStripExistence

/-! The return from any lifted copy of the section, uniformly in
the section number. The disturbance need not be periodic. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows
open Coordinate

variable {w : List Letter} {H N e : ℕ} {t : Time} {x v : ℝ → State} {d : ℝ → ℝ}

theorem driven_period (w : List Letter) (H N : ℕ) (p : Input) (θ q : ℝ) (j : ℤ) :
    driven w center H N p (θ+j*c) q = driven w center H N p θ q := by
  unfold driven
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [pulse,kernel,show θ+j*c-center i = θ-center i+j*(2*π) by unfold c; ring,
    Real.cos_add_int_mul_two_pi]

theorem Trajectory.shift {j : ℤ} (h : Trajectory w e H N t x v d (j*c) (j*c+c)) :
    Trajectory w e H N t (fun s => x (s+j*c)) (fun s => v (s+j*c)) (fun s => d (s+j*c)) 0 c := by
  have hs (s : ℝ) (hs : s ∈ Icc (0:ℝ) c) : s+j*c ∈ Icc (j*c) (j*c+c) := by
    constructor <;> linarith [hs.1,hs.2]
  refine ⟨h.cont.comp (continuous_id'.add continuous_const).continuousOn hs,
    fun s hu => ?_,fun s hu => ?_,fun s hu => h.perturb _ (hs s hu)⟩
  · simpa using! (h.deriv _ (hs s hu)).scomp s ((hasDerivAt_id' s).add_const (j*c))
  rw [h.ode _ (hs s hu),driven_period]

theorem return_estimates {m : ℕ} (P : MvPolynomial (Vars m) ℤ)
    (a : Axis m → ℕ) (D J : ℕ) :
    ∃ (w : List Letter) (H N B M : ℕ), 0 < H ∧ 2 ≤ N ∧ 0 < B ∧ 0 < M ∧
      (Fraction (fun r => (angular w H N r).1) ∧ Fraction (fun r => (angular w H N r).2)) ∧
      ∀ (e : ℕ) (R : ℝ), 1 ≤ R → ∀ q, Decays (N+1) q →
      (∀ t, ContDiff ℝ 1 (fun p : ℝ × State => q t p.1 p.2)) →
      ∀ᶠ T : ℝ in atTop, ∀ ht : 0 < T,
        (∀ s (z : State), |z.1| ≤ R → ∃ x, x s = z ∧ Driven w H N e ⟨T,ht⟩ q x s (s+c)) ∧
        (∀ s u x, Driven w H N e ⟨T,ht⟩ q x s u → s ≤ u → u ≤ s + c →
          |(x s).1| ≤ R → |(x u).1 - (x s).1| ≤ drift w.length T) ∧
        (∀ (j : ℤ) x, Driven w H N e ⟨T,ht⟩ q x (j*c) (j*c+c) → |(x (j*c)).1| ≤ R →
          ‖x (j*c+c) - x (j*c) - (T^B)⁻¹ •
            ((c^M * test P a D e T (x (j*c)).1 (x (j*c)).2,0) : State)‖ ≤
              (T^(B+(J+3)))⁻¹) := by
  obtain ⟨w,H,N,b,M,hH,hN,hb,hM,h⟩ := clock P a D J
  refine ⟨w,H,N,H*b,M,hH,hN,Nat.mul_pos hH hb,hM,Fraction.angular_rat _ _ _,
    fun e R hR q hq hq₁ => ?_⟩
  filter_upwards [h,eventually_ge_atTop (e:ℝ),eventually_ge_atTop (R+2),
    eventual_drift w.length,hq.local_bound hR] with T hh he hT hd hq'
  intro ht
  obtain ⟨hs,hc⟩ := hh ht e he
  have short : ∀ s u x, Driven w H N e ⟨T,ht⟩ q x s u → s ≤ u → u ≤ s + c →
      |(x s).1| ≤ R → |(x u).1 - (x s).1| ≤ drift w.length T := by
    intro s u x hx hl hu hi
    obtain ⟨v,d,hv⟩ := hx.restrict hl hu hi (by change R+1 ≤ T; linarith) hd (hq' ht) hs
    exact hs _ _ _ _ _ hv hl hu (by linarith)
  refine ⟨driven_exists hR hd (hq' ht) (hq₁ _) short,short,?_⟩
  intro j x hx hi
  obtain ⟨v,d,hv⟩ := hx.restrict (by linarith [c_pos]) le_rfl hi (by change R+1 ≤ T; linarith)
    hd (hq' ht) hs
  have hret := hc _ _ _ hv.shift (by simp only [zero_add]; change |(x (j*c)).1|+2 ≤ T; linarith)
  simpa only [zero_add,add_comm c] using hret

end Stability.Pulses.Word
