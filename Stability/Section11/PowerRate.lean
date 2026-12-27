import Mathlib

/-! Compare errors with all powers of a positive scale tending to zero.
One ultrafilter extending the tails is used throughout the proof. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology

abbrev along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

theorem late (k : ℕ) : ∀ᶠ i in along, k ≤ i :=
  (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)

structure Rate where
  val : ℕ → ℝ
  pos : ∀ᶠ i in along, 0 < val i
  small : Tendsto val along (𝓝 0)

def Flat {E : Type} [NormedAddCommGroup E] (r : Rate) (x : ℕ → E) :=
  ∀ k : ℕ, ∀ᶠ i in along, ‖x i‖ < r.val i ^ k

variable {E : Type} [NormedAddCommGroup E] {r : Rate} {x y : ℕ → E}

theorem Rate.lt_one (r : Rate) : ∀ᶠ i in along, r.val i < 1 :=
  r.small.eventually_lt_const zero_lt_one

theorem Rate.factor (r : Rate) (c : ℝ) : ∀ᶠ i in along, c * r.val i < 1 :=
  (r.small.const_mul c).eventually_lt_const (by simp)

theorem Flat.zero (r : Rate) (E : Type) [NormedAddCommGroup E] :
    Flat r (fun _ => (0:E)) := by
  intro k
  filter_upwards [r.pos] with i hi
  rw [norm_zero]
  exact pow_pos hi _

theorem Flat.congr (h : Flat r x) (he : x =ᶠ[along] y) : Flat r y := by
  intro k
  filter_upwards [h k,he] with i hi heq
  rwa [← heq]

theorem Flat.small (h : Flat r x) : Tendsto x along (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro c hc
  filter_upwards [h 1,r.small.eventually_lt_const hc] with i hi he
  rw [dist_zero_right]
  exact hi.trans (by simpa)

theorem Flat.bound {G : Type} [NormedAddCommGroup G] {z : ℕ → G}
    (h : Flat r x) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᶠ i in along, ‖z i‖ ≤ C * ‖x i‖) : Flat r z := by
  intro k
  filter_upwards [he,h (k+1),r.factor C,r.pos] with i hb hsmall hs hp
  calc
    _ ≤ C * ‖x i‖ := hb
    _ ≤ C * r.val i ^ (k + 1) := mul_le_mul_of_nonneg_left hsmall.le hc
    _ = (C * r.val i) * r.val i ^ k := by rw [pow_succ',mul_assoc]
    _ < r.val i ^ k := mul_lt_of_lt_one_left (pow_pos hp _) hs

theorem Flat.mono {G : Type} [NormedAddCommGroup G] {z : ℕ → G}
    (h : Flat r x) (he : ∀ᶠ i in along, ‖z i‖ ≤ ‖x i‖) : Flat r z :=
  fun k => (he.and (h k)).mono (fun _ hi => hi.1.trans_lt hi.2)

theorem Flat.add (h : Flat r x) (g : Flat r y) : Flat r (fun i => x i + y i) := by
  intro k
  filter_upwards [h (k+1),g (k+1),r.factor 2,r.pos] with i hi hj he hp
  refine (norm_add_le _ _).trans_lt ((add_lt_add hi hj).trans ?_)
  rw [← two_mul,pow_succ',← mul_assoc]
  exact mul_lt_of_lt_one_left (pow_pos hp _) he

theorem Flat.sub (h : Flat r x) (g : Flat r y) : Flat r (fun i => x i - y i) := by
  simp only [sub_eq_add_neg]
  exact h.add (g.mono (Eventually.of_forall fun _ => (norm_neg _).le))

theorem Flat.less (h : Flat r x) (g : ¬ Flat r y) : ∀ᶠ i in along, ‖x i‖ < ‖y i‖ := by
  by_contra hc
  exact g (h.mono ((Ultrafilter.eventually_not.mpr hc).mono fun _ hi => le_of_not_gt hi))

theorem Flat.faster {s : Rate} (h : Flat s x) (g : Flat r s.val) : Flat r x := by
  refine g.mono ?_
  filter_upwards [h 1,s.pos] with i hi hp
  rw [Real.norm_eq_abs,abs_of_pos hp]
  exact (show ‖x i‖ < s.val i by simpa using hi).le

end Stability.PowerBound
