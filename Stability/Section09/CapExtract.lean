import Stability.Section09.CapMean
import Stability.Section09.ExtendedPeriod

/-! # Recovering a selected affine orbit from a typical compact orbit -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS

def speed (a : ℝ) (m : ℕ) (Y : Cap ι) := a * (Y none ^ 2) ^ m

theorem speed_pos {a : ℝ} (ha : 0 < a) (m : ℕ) {Y : Cap ι} (hy : Y none ≠ 0) :
    0 < speed a m Y := mul_pos ha (pow_pos (sq_pos_of_ne_zero hy) m)

theorem speed_le {a : ℝ} (ha : a ≤ 1) (m : ℕ) [Fintype ι] {Y : Cap ι} (hy : size Y = 1) :
    speed a m Y ≤ 1 :=
  (mul_le_of_le_one_left (pow_nonneg (sq_nonneg _) m) ha).trans
    (pow_le_one₀ (sq_nonneg _) (top_le_one hy))

theorem speed_moment {a : ℝ} (ha : a ≤ 1) (m : ℕ) [Fintype ι] {Y : Cap ι}
    (hy : size Y = 1) (hw : Y none ≠ 0) :
    size (affine Y)^m * speed a m Y ≤ 1 := by
  rw [speed,mul_comm, mul_assoc,← mul_pow]
  exact (mul_le_of_le_one_left
    (pow_nonneg (mul_nonneg (sq_nonneg _) (size_nonneg _)) m) ha).trans
    (pow_le_one₀ (mul_nonneg (sq_nonneg _) (size_nonneg _)) (size_affine hy hw))

structure Typical (w : ℝ → ℝ) (g : ℝ → Vec κ) : Prop where
  rate : ∃ c, 0 < c ∧ Avg w c ∧ Avg (fun t => w (-t)) c
  tests : ∀ i, ∃ m, Avg (fun t => g t i) m

open Rates.Universal
namespace Tests.Data
variable {N H : ℕ} {D : Data N H} {a b k : ℝ} {e m : ℕ}
  {Y : ℝ → Cap (Extra N)} {V : ℝ → Cap (Out H)}
  {P : ℝ → Vec (Extra N)} {g : ℝ → Vec (Out H)}

structure Regular (D : Data N H) (e m : ℕ) (a b k : ℝ)
    (Y : ℝ → Cap (Extra N)) (V : ℝ → Cap (Out H))
    (P : ℝ → Vec (Extra N)) (g : ℝ → Vec (Out H)) : Prop extends PairPath Y V P g where
  pos : 0 < a
  unit : a ≤ 1
  second : 0 < b
  gain : 0 < k
  inside : ∀ t, Interior (Y t) (V t)
  hp : ∀ t, P t = speed a m (Y t) • D.dynamics e a⁻¹ (affine (Y t))
  hg : ∀ t, g t = (k * speed a m (Y t)) • D.output b (affine (Y t))

namespace Regular
variable (h : Regular D e m a b k Y V P g)
include h

theorem fast (t : ℝ) : 0 < speed a m (Y t) :=
  speed_pos h.pos _ (h.inside t).1

theorem cont : Continuous (speed a m ∘ Y) := by
  have hY := h.toPairPath.base_cont
  unfold speed
  fun_prop

theorem test_cont (i : Out H) : Continuous (fun t => D.output b (affine (Y t)) i) := by
  have hg := (continuous_apply i).comp h.drift
  have hw := continuous_const (y := k) |>.mul h.cont
  convert (hg.div hw (fun t => (mul_pos h.gain (h.fast t)).ne')) using 1
  funext t
  change D.output b (affine (Y t)) i = g t i / (k * speed a m (Y t))
  rw [h.hg t,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (mul_pos h.gain (h.fast t)).ne']

theorem primitive_returns (hv : Returns V) : Returns (primitive ∘ V) :=
  hv.map_at (primitive_at (h.inside 0).2)

theorem vanish (hs : D.Specification) (hv : Returns V) (t : ℝ) :
    D.residuals (affine (Y t)) = 0 := by
  let f := fun z : Vec (Out H) => z (.inl D.residual) + z (.inr 0)
  have hr := (h.primitive_returns hv).map (show Continuous f by unfold f; fun_prop)
  let G := fun t => k * speed a m (Y t) * D.residuals (affine (Y t))
  have hd (t : ℝ) : HasDerivAt (f ∘ primitive ∘ V) (G t) t := by
    have hi := hasDerivAt_pi.mp (project_acc (h.right t) (h.inside t).2)
    apply ((hi (.inl D.residual)).add (hi (.inr 0))).congr_deriv
    rw [h.hg t]
    exact (mul_add _ _ _).symm
  exact (mul_eq_zero.mp (hr.vanish hd (fun t =>
    mul_nonneg (mul_pos h.gain (h.fast t)).le (D.residuals_nonneg hs _) ) t)).resolve_left
    (mul_pos h.gain (h.fast t)).ne'

theorem mean (hv : Returns V) (ht : Typical (speed a m ∘ Y) g) (i : Out H) :
    Avg (fun t => k * speed a m (Y t) * D.output b (affine (Y t)) i) 0 := by
  have hi := zero_mean ((h.primitive_returns hv).forward.map (continuous_apply i))
    (fun t => hasDerivAt_pi.mp (project_acc (h.right t) (h.inside t).2) i)
    ((continuous_apply i).comp h.drift) (ht.tests i)
  simp only [h.hg,Pi.smul_apply,smul_eq_mul] at hi
  exact hi

theorem affine_motion (hw : PositiveIntegralClock (speed a m ∘ Y)) (t : ℝ) :
    HasDerivAt (affine ∘ Y ∘ hw.orderIso.symm)
      (D.dynamics e a⁻¹ (affine (Y (hw.orderIso.symm t)))) t := by
  have hd := project_base (h.left (hw.orderIso.symm t)) (h.inside _).1
  apply (hd.scomp t (hw.symm_hasDerivAt t)).congr_deriv
  rw [h.hp,Function.comp_apply,inv_smul_smul₀ (h.fast _).ne']

theorem recover (hs : D.Specification) (hm : 1 ≤ m) (hy : Returns Y)
    (hv : Returns V) (ht : Typical (speed a m ∘ Y) g) :
    (∃ j, ¬ U e j ∧ a*b = scale j) ∧ ∀ T : ℝ, 0 < T → Y T ≠ Y 0 := by
  obtain ⟨c,hc,hw,hw'⟩ := ht.rate
  let C := Avg.clock h.cont h.fast hw hw' hc
  let x := affine ∘ Y ∘ C.orderIso.symm
  have hr : ForwardRecurrentAt x 0 :=
    (hy.map_at (affine_at (h.inside 0).1)).forward.inverseClock C
  have hx : ∀ t, HasDerivAt x (D.dynamics e a⁻¹ (x t)) t := h.affine_motion C
  have hz : ∀ t, D.residuals (x t) = 0 := fun t => h.vanish hs hv (C.orderIso.symm t)
  have ha : ∀ i, Select.MeanZero fun t => D.output b (x t) i :=
    fun i => average_transfer C hw hc (h.test_cont i) h.gain (h.mean hv ht i)
  constructor
  · refine D.classify (x := x) (e := e) hs h.pos h.unit h.second hx hr hz ha hm ?_
    exact moment_transfer C (x := affine ∘ Y) (m := m) (projection_cont h.toPairPath.base_cont (fun t => (h.inside t).1))
      hw hc (fun t => speed_moment h.unit m (h.base t) (h.inside t).1)
  · intro T hT he
    have hT' := C.orderIso.strictMono hT
    rw [C.orderIso_zero] at hT'
    apply D.no_return (x := x) (e := e) hs h.pos h.unit h.second hx hr hz ha hT'
    simp only [x,Function.comp_apply,C.orderIso.symm_apply_apply,C.symm_zero,he]

end Regular

end Tests.Data
end Stability.Reward
