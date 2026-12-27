import Stability.Section07.Cuts

/-! The protected passage in physical time. Inside the inspection band
the time-change factor is between √(Q/2)^d and 2^d times this value.
The common factor cancels from the cost comparison. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Filter Topology Real Set

structure Budget where
  u₀ : ℝ
  C : ℝ
  p : ℕ
  slow : 0 < u₀
  cost : 0 < C

namespace Budget
variable (b : Budget)

def speed (J : ℕ) := Barrier.speed J (1/2) b.u₀
def duration (T : ℕ) := b.C * ((T:ℝ)+1)^b.p
def loss (γ : ℝ) (d : ℕ) := (2:ℝ)^d * (3*γ)
def scaleFactor (Q : ℝ) (d : ℕ) := sqrt (Q/2)^d

theorem speed_pos (J : ℕ) : 0 < b.speed J := Barrier.speed_pos (by norm_num) b.slow

def threshold (R w γ : ℝ) (d J : ℕ) (hR : 2 < R) (hw : 0 < w) (hg : 0 < γ) :=
  (Barrier.uniform_cost hR (show 0 < loss γ d by unfold loss; positivity)
    b.cost (b.speed_pos J) hw J b.p).choose

theorem threshold_spec {R w γ Q : ℝ} {d J k T : ℕ}
    (hR : 2 < R) (hw : 0 < w) (hg : 0 < γ)
    (hk : b.threshold R w γ d J hR hw hg ≤ k)
    (hq : 0 < Q) (hle : Q ≤ 1/R^(T+1)) :
    scaleFactor Q d * (loss γ d * (2*Q)^(k-4*J)) * b.duration T <
      scaleFactor Q d * (b.speed J * Q^(8*J)) * (w/2) := by
  have h := ((Barrier.uniform_cost hR (show 0 < loss γ d by unfold loss; positivity)
    b.cost (b.speed_pos J) hw J b.p).choose_spec k hk).2 T Q hq hle
  rw [mul_assoc, mul_assoc (scaleFactor _ _)]
  exact mul_lt_mul_of_pos_left h (by unfold scaleFactor; positivity)

end Budget

variable {n e : ℕ} {K : ℝ} {F : Space n → Space n} {x : Space n}
  {A : Law F} {B : Frame e K} {b : Budget}
  {u : ℝ → Space n} {φ σ : ℝ → ℝ} {i : ℕ}

/-- Information from one selected chart orbit. The speed equation and
the budget are required only when the radius passes the B test.
Transversality concerns only the success disk. -/
structure Chart (A : Law F) (B : Frame e K) (b : Budget) (i : ℕ)
    (u : ℝ → Space n) (φ σ : ℝ → ℝ) : Prop where
  init : φ 0 ∈ Ioo 0 B.w
  transverse : ∀ j : ℕ, ∀ t : ℝ, 0 < t → φ t = j * B.w → 0 < A.angular (u t)
  cont : ContinuousOn σ (Ici 0)
  velocity : ∀ t : ℝ, 0 < t → |radius (u t)^2 / B.S.q i - 1| < B.δ/2 →
    ∃ z V Ψ d y : ℝ, b.u₀ ≤ z ∧ 1 ≤ V ∧ 1 ≤ Ψ ∧
      HasDerivAt σ (radius (u t)^A.d * (A.χ (u t) * z *
        Barrier.denominator A.J B.a (radius (u t)^2) d y * V * Ψ)) t
  duration : ∀ (j : ℕ) (a c : ℝ), 0 ≤ a → a ≤ c →
    (∀ t ∈ Icc a c, φ t ∈ Icc (j*B.w) ((j+1:ℝ)*B.w)) →
    (∀ t ∈ Icc a c, |radius (u t)^2 / B.S.q i - 1| < B.δ/2) →
    σ c - σ a ≤ b.duration (B.T i)

namespace Chart
open Budget
variable (h : Chart A B b i u φ σ) (g : A.Angle x u φ)
include h g

theorem stays {a c : ℝ} (j : ℕ) (ha : 0 ≤ a) (hac : a ≤ c) (hj : j*B.w ≤ φ a) :
    j*B.w ≤ φ c := by
  apply no_reverse g.cont g.velocity _ (h.transverse j) ha hj hac
  cases j with
  | zero => simpa using h.init.1.ne'
  | succ l =>
    have hp := B.turn
    have hn : 0 ≤ (l:ℝ) * B.w := by positivity
    push_cast
    linarith [h.init.2]

theorem band {t : ℝ} (ht : 0 < t)
    (hs : |radius (u t)^2/B.S.q i - 1| < B.δ/2) :
    ∃ v, HasDerivAt σ v t ∧
      scaleFactor (B.S.q i) A.d * (b.speed A.J * B.S.q i^(8*A.J)) ≤ v ∧
      A.angular (u t) - A.rate (u t) ≤ scaleFactor (B.S.q i) A.d *
        (loss A.γ A.d * (2*B.S.q i)^(A.k-4*A.J)) := by
  have hq := B.S.pos i
  have hp := g.pos ht.le
  have hm := g.inside ht.le
  have hg := A.damping
  have hd := B.small
  have h₁ : B.S.q i/2 ≤ radius (u t)^2 :=
    (show B.S.q i/2 = 1/2*B.S.q i by ring) ▸
      (le_div_iff₀ hq).mp (by linarith [(abs_lt.mp hs).1])
  have h₂ : radius (u t)^2 ≤ 2*B.S.q i :=
    (div_le_iff₀ hq).mp (by linarith [(abs_lt.mp hs).2])
  have hr₁ := (sqrt_le_iff.mpr ⟨hp.le,h₁⟩)
  have hr₂ : radius (u t) ≤ 2*sqrt (B.S.q i/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith
  obtain ⟨z,V,Ψ,d,y,hz,hV,hΨ,hv⟩ := h.velocity t ht hs
  have hχ : 1/2 ≤ A.χ (u t) := by
    have hlow := (abs_le.mp (A.parity _ hm)).1
    linarith [pow_le_one₀ (sq_nonneg (radius (u t))) (pow_le_one₀ hp.le hm)
      (n := A.k - 4*A.J)]
  have ha : (1:ℝ)/2 * B.S.q i ≤ B.a :=
    Angle.static_lower zero_lt_one (by linarith [B.large] : 1 ≤ B.R) B.near₁
  have hs' := Barrier.chart_lower (J := A.J) d y (by linarith : B.δ < 1) hq
    (by norm_num : (0:ℝ)<1/2) ha b.slow hz hχ hV hΨ hs
  refine ⟨_,hv,mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) hr₁ _) hs'
    (mul_nonneg (b.speed_pos _).le (by positivity)) (by positivity),?_⟩
  refine (A.unit_loss hm).2.trans ?_
  have hu := mul_le_mul (pow_le_pow_left₀ hp.le hr₂ A.d)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₂ (A.k-4*A.J))
      (show 0 ≤ 3*A.γ by positivity)) (by positivity) (by positivity)
  unfold scaleFactor loss
  rw [mul_pow] at hu
  exact hu.trans_eq (by ring)


def level (u : ℝ → Space n) (φ : ℝ → ℝ) (w : ℝ) (j : ℕ) (t : ℝ) :=
  log (radius (u t)) - (φ t - j*w)

/-- A segment between two cuts, with the last segment allowed to
terminate before its next cut. The clock is physical time. -/
theorem passage (j : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hφ : ∀ t ∈ Icc a c, φ t ∈ Icc (j*B.w) ((j+1:ℝ)*B.w)) :
    Barrier.Passage (B.S.q i) B.δ B.w
      (scaleFactor (B.S.q i) A.d * (loss A.γ A.d * (2*B.S.q i)^(A.k-4*A.J)))
      (scaleFactor (B.S.q i) A.d * (b.speed A.J * B.S.q i^(8*A.J)))
      (b.duration (B.T i)) (level u φ B.w j a) (level u φ B.w j c) := by
  have ht : 0 ≤ c-a := sub_nonneg.mpr hac
  have hm : MapsTo (fun t => a+t) (Icc 0 (c-a)) (Ici 0) := fun _ ht => add_nonneg ha ht.1
  have hu : MapsTo (fun t => a+t) (Icc 0 (c-a)) (Icc a c) :=
    fun _ ht => ⟨le_add_of_nonneg_right ht.1,by linarith [ht.2]⟩
  have hc : ContinuousOn (fun t => a+t) (Icc 0 (c-a)) := by fun_prop
  have hb : ContinuousOn (level u φ B.w j) (Ici 0) :=
    g.log_cont.sub (g.cont.sub continuousOn_const)
  refine ⟨c-a,fun t => level u φ B.w j (a+t),fun t => radius (u (a+t)),fun t => σ (a+t),ht,
    by simp,by simp,hb.comp hc hm,h.cont.comp hc hm,?_,?_,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hφ _ (hu ht)
    refine ⟨g.pos (hm ht),?_⟩
    unfold level
    constructor <;> linarith
  · intro t ht
    have hp : 0 < a+t := add_pos_of_nonneg_of_pos ha ht.1
    have hd := (A.log_deriv g.sol hp (g.alive _ hp.le)).fun_sub
      ((g.velocity _ hp).sub_const (j*B.w))
    have hd' : HasDerivAt (fun t => level u φ B.w j (a+t))
        (A.rate (u (a+t))-A.angular (u (a+t))) t := by
      simpa only [mul_one,Function.comp_def,level] using hd.comp t ((hasDerivAt_id' t).const_add a)
    refine ⟨hd'.differentiableAt,?_,fun hs => ?_⟩
    · have hv := (A.unit_loss (g.inside hp.le)).1
      have hg := A.damping
      have hrt := g.pos hp.le
      rw [hd'.deriv]
      exact sub_nonpos.mpr (sub_nonneg.mp ((show 0 ≤ radius (u (a+t))^A.d *
        (A.γ/2*(radius (u (a+t))^2)^(A.k-4*A.J)) by positivity).trans hv))
    obtain ⟨v,hv,h₁,h₂⟩ := h.band g hp hs
    have hv' : HasDerivAt (fun s => σ (a+s)) v t := by
      simpa only [mul_one,Function.comp_def] using hv.comp t ((hasDerivAt_id' t).const_add a)
    exact ⟨hv'.differentiableAt,by rwa [hv'.deriv],by rwa [hd'.deriv,neg_sub]⟩
  intro x y hxy hi htest
  have hx := hi (left_mem_Icc.mpr hxy)
  have hy := hi (right_mem_Icc.mpr hxy)
  apply h.duration j (a+x) (a+y) (hm hx) (add_le_add_right hxy a)
  · exact fun _ hs => hφ _ (Icc_subset_Icc (hu hx).1 (hu hy).2 hs)
  intro s hs
  have hs' : s-a ∈ Icc x y := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  simpa using htest _ hs'

end Chart
end Stability.Radial
