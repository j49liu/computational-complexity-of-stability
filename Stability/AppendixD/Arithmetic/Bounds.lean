import Stability.AppendixD.Arithmetic.Interface

/-! Integral orders of growth along a sequence of clock parameters.
We use these bounds both to recover a lattice point from a small
penalty and to estimate the penalty along the sequence chosen from
unbounded lattice points. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Filter Real Asymptotics Topology

structure Scale where
  t : ℕ → ℝ
  large : Tendsto t atTop atTop

namespace Scale
variable {E : Type} [NormedAddCommGroup E] {s : Scale}
variable {a b : ℤ} {f g : ℕ → ℝ} {X Y : ℕ → E}

def Growth (s : Scale) (f : ℕ → E) (a : ℤ) :=
  f =O[atTop] fun n => s.t n ^ a

theorem pos (s : Scale) : ∀ᶠ n in atTop, 0 < s.t n :=
  s.large.eventually (eventually_gt_atTop _)

theorem Growth.bound (h : s.Growth X a) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ‖X n‖ ≤ C * s.t n ^ a := by
  obtain ⟨c,hc,h⟩ := IsBigO.exists_pos h
  refine ⟨c,hc,?_⟩
  filter_upwards [h.bound,s.pos] with n hn hp
  simpa only [Real.norm_eq_abs,abs_of_pos (zpow_pos hp a)] using hn

theorem Growth.enlarge (h : s.Growth X a) (le : a ≤ b) : s.Growth X b := by
  apply IsBigO.trans h
  refine IsBigO.of_bound 1 ?_
  filter_upwards [s.large.eventually (eventually_ge_atTop 1)] with n hn
  have hp : 0 < s.t n := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (zpow_pos hp _),one_mul]
  exact zpow_le_zpow_right₀ hn le

theorem Growth.small (h : s.Growth X a) (ha : a < 0) : Tendsto X atTop (𝓝 0) :=
  IsBigO.trans_tendsto h ((tendsto_zpow_atTop_zero ha).comp s.large)

theorem Growth.congr (h : s.Growth X a) (he : ∀ n, X n = Y n) : s.Growth Y a :=
  IsBigO.congr h he fun _ => rfl

theorem Growth.eventuallyEq (h : s.Growth X a) (he : ∀ᶠ n in atTop, X n = Y n) :
    s.Growth Y a := IsBigO.congr' h he EventuallyEq.rfl

theorem Growth.add (h : s.Growth X a) (h' : s.Growth Y a) :
    s.Growth (fun n => X n + Y n) a := IsBigO.add h h'

theorem Growth.sub (h : s.Growth X a) (h' : s.Growth Y a) :
    s.Growth (fun n => X n - Y n) a := IsBigO.sub h h'

theorem Growth.mul (h : s.Growth f a) (h' : s.Growth g b) :
    s.Growth (fun n => f n * g n) (a+b) := by
  apply IsBigO.congr' (IsBigO.mul h h') EventuallyEq.rfl
  filter_upwards [s.pos] with n hn
  exact (zpow_add₀ hn.ne' _ _).symm

theorem Growth.pow (h : s.Growth f a) (d : ℕ) :
    s.Growth (fun n => f n ^ d) (a*d) := by
  apply IsBigO.congr (IsBigO.pow h d) (fun _ => rfl)
  intro n
  simp [zpow_mul]

theorem Growth.scale (h : s.Growth f a) (c : ℝ) :
    s.Growth (fun n => c * f n) a := IsBigO.const_mul_left h c

theorem Growth.norm (h : s.Growth X a) : s.Growth (fun n => ‖X n‖) a :=
  IsBigO.norm_left h

theorem Growth.neg (h : s.Growth f a) : s.Growth (fun n => -f n) a :=
  IsBigO.neg_left h

theorem Growth.abs (h : s.Growth f a) : s.Growth (fun n => |f n|) a :=
  h.norm.congr fun _ => Real.norm_eq_abs _

theorem Growth.le (h : s.Growth f a) (hd : ∀ᶠ n in atTop, ‖X n‖ ≤ f n) :
    s.Growth X a := by
  refine IsBigO.trans (g := f) (IsBigO.of_bound 1 ?_) h
  filter_upwards [hd] with n hn
  simpa [Real.norm_eq_abs] using hn.trans (le_abs_self _)

theorem Growth.leAbs (h : s.Growth f a) (hd : ∀ᶠ n in atTop, |g n| ≤ f n) :
    s.Growth g a := h.le (by simpa only [Real.norm_eq_abs] using hd)

theorem constant (s : Scale) (c : ℝ) : s.Growth (fun _ => c) 0 := by
  refine IsBigO.of_bound |c| ?_
  simp

theorem power (s : Scale) (d : ℕ) : s.Growth (fun n => s.t n ^ d) d := by
  unfold Growth
  simp only [zpow_natCast]
  exact isBigO_refl _ _

theorem unit (s : Scale) : s.Growth s.t 1 := by simpa using s.power 1

theorem zpower (s : Scale) (a : ℤ) : s.Growth (fun n => s.t n ^ a) a := isBigO_refl _ _

theorem Growth.sqBound (h : s.Growth f (2*a))
    (hd : ∀ᶠ n in atTop, g n ^ 2 ≤ f n) : s.Growth g a := by
  refine IsBigO.of_pow (n := 2) (by decide) ?_
  rw [mul_comm,show (2:ℤ) = ↑(2:ℕ) by simp] at h
  have h' : s.Growth (fun n => g n ^ 2) (a * ↑(2:ℕ)) :=
    h.leAbs (hd.mono fun n hn => by rw [abs_of_nonneg (sq_nonneg _)]; exact hn)
  apply IsBigO.congr h' (fun _ => rfl)
  intro n
  simp [zpow_mul]

theorem growth_pi {ι : Type} [Fintype ι] {X : ℕ → ι → ℝ} :
    s.Growth X a ↔ ∀ i, s.Growth (fun n => X n i) a := isBigO_pi

theorem growth_sum {ι : Type} [Fintype ι] {X : ℕ → ι → ℝ}
    (h : ∀ i, s.Growth (fun n => X n i) a) : s.Growth (fun n => ∑ i, X n i) a := by
  classical
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact isBigO_zero _ _
  | @insert i u hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem poly_difference {ι : Type} [Fintype ι] {X Y : ℕ → ι → ℝ}
    {C : ℝ} {d e : ℕ} {Q : ℕ → (ι → ℝ) → ℝ}
    (h : Scalar.PolyLip Q C d) (hx : s.Growth X 1) (hy : s.Growth Y 1)
    (hd : s.Growth (fun n => X n - Y n) a) :
    s.Growth (fun n => Q e (X n) - Q e (Y n)) (↑d + a) := by
  have hb := (((s.constant (1 + e)).enlarge (by decide : (0:ℤ) ≤ 1)).add hx.norm).add hy.norm
  apply (((hb.pow d).scale C).mul hd.norm).enlarge (by simp) |>.leAbs
  exact Eventually.of_forall fun n => h e (X n) (Y n)


theorem Growth.divTime (h : s.Growth f a) :
    s.Growth (fun n => f n / s.t n) (a-1) := by
  simpa [div_eq_mul_inv,sub_eq_add_neg] using h.mul (s.zpower (-1))

theorem Growth.removePower {d : ℕ} (h : s.Growth (fun n => s.t n ^ d * f n) a) :
    s.Growth f (a-↑d) := by
  rw [sub_eq_add_neg]
  apply (h.mul (s.zpower (-↑d))).eventuallyEq
  filter_upwards [s.pos] with n hn
  rw [zpow_neg,zpow_natCast]
  field_simp

theorem Growth.cosUpper (h : s.Growth f a) :
    s.Growth (fun n => 1 - cos (2 * π * f n)) (2*a) := by
  apply (((h.scale (2 * π)).pow 2).scale (1/2)).enlarge (by push_cast; omega) |>.leAbs
  filter_upwards with n
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2*π*f n)]

theorem Growth.sinError (h : s.Growth f a) :
    s.Growth (fun n => sin (2 * π * f n) - 2 * π * f n) (3*a) := by
  apply ((((h.scale (2 * π)).abs).pow 3).scale (1/6)).enlarge (by push_cast; omega) |>.leAbs
  filter_upwards with n
  rw [abs_sub_comm]
  linarith [Real.abs_sub_sin_le (2*π*f n)]

theorem Growth.cosLower (h : s.Growth (fun n => 1 - cos (2 * π * f n)) (2*a)) :
    s.Growth (fun n => f n - round (f n)) a := by
  apply h.sqBound
  filter_upwards with n
  linarith [Pulses.cosine_gap (f n),sq_nonneg (f n - round (f n))]

end Scale
end Stability.Isolation.Arithmetic
