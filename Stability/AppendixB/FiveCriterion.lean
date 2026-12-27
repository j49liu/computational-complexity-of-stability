import Stability.AppendixB.FiveSmall
import Stability.AppendixB.FiveIntervalPeak
import Stability.AppendixB.FiveProgramSeries

/-!
# From the scalar estimate to Lyapunov stability

Only nonnegative times are used. LS quantifies over every forward
solution, and its existence clause is retained. The negative direction
uses exact resonance at real positive initial data.
-/

noncomputable section
namespace Stability.Five
open Plane Real Set Filter Topology Program

abbrev Point := (ℂ × ℂ) × ℝ

def r₀ (x : Point) := ‖x.1.1‖
def u₀ (x : Point) := ‖x.1.2‖^2

def Retained (k e : ℕ) (C r u : ℝ) (p : ℕ → ℝ) (y : ℝ → ℝ) (N : ℕ) :=
  ∀ a b, 0 ≤ a → a < b →
    |y b - y a - amplitude k e N * r^N * p N *
      ∫ t in a..cut (ω r N) a b, amp u (row N) y t| ≤
      C * (u*r + (1+row N) * (amplitude k e N * r^N))

def Prepared (k e : ℕ) (C : ℝ) (x : Point) (γ : ℝ → Point) : Prop :=
  (∀ t ≥ 0, ‖(γ t).1‖ ≤ ‖x.1‖) ∧
  ((r₀ x = 0 ∨ u₀ x = 0) → ∀ t ≥ 0, (γ t).2 = x.2) ∧
  (0 < r₀ x → r₀ x ≤ 1/2 → 0 < u₀ x → u₀ x ≤ 1/2 →
    ∃ p : ℕ → ℝ, (x.1.1 = (↑(r₀ x) : ℂ) → x.1.2 = (↑‖x.1.2‖ : ℂ) → ∀ n, p n = 1) ∧
    ∀ N : ℕ, |(N:ℝ)-2/(r₀ x)^2| ≤ 1/2 →
      Retained k e C (r₀ x) (u₀ x) p (fun t => (γ t).2) N)

variable {k e : ℕ} {C r u : ℝ}

theorem nearest (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ N : ℕ, |(N:ℝ) - 2/r^2| ≤ 1/2 ∧ 1 ≤ (N:ℝ)*r^2 ∧ (N:ℝ)*r^2 ≤ 3 := by
  let z := 2/r^2 + 1/2
  have h₀ := Nat.floor_le (by unfold z; positivity : 0 ≤ z)
  have h₁ := Nat.lt_floor_add_one z
  have ha : |(⌊z⌋₊:ℝ)-2/r^2| ≤ 1/2 := by
    unfold z at *
    rw [abs_le]; constructor <;> linarith
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg r)
  rw [← abs_of_nonneg (sq_nonneg r)] at hb
  have h₂ : |((⌊z⌋₊:ℝ)-2/r^2)*r^2| ≤ 1/2*r^2 := by
    rw [abs_mul]; simpa [abs_of_nonneg (sq_nonneg r)] using hb
  rw [sub_mul,div_mul_cancel₀ _ (by positivity),abs_le] at h₂
  exact ⟨_,ha,by nlinarith,by nlinarith⟩

theorem stable_of_prepared (hc : 0 ≤ C)
    (sol : ∀ x, ∃ γ, ODE.Solves (field k e) x γ)
    (prep : ∀ x γ, ODE.Solves (field k e) x γ → Prepared k e C x γ) (h : FiniteRows e) :
    ODE.LS (field k e) := by
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := small_excursions h k hc (half_pos hε)
  refine ⟨min δ (min (1/2) (ε/2)),by positivity,fun x hx => ⟨sol x,?_⟩⟩
  intro γ hγ t ht
  obtain ⟨hb,hz,ha⟩ := prep x γ hγ
  rw [Prod.norm_def,max_lt_iff] at hx
  obtain ⟨hx₁,hx₂⟩ := hx
  have hh := (lt_min_iff.mp (lt_min_iff.mp hx₁).2).2
  have hy : |x.2| < ε/2 := (lt_min_iff.mp (lt_min_iff.mp hx₂).2).2
  rw [Prod.norm_def,max_lt_iff]
  refine ⟨(hb t ht).trans_lt (hh.trans (half_lt_self hε)),?_⟩
  by_cases hr : r₀ x = 0 ∨ u₀ x = 0
  · rw [hz hr t ht]; exact hy.trans (half_lt_self hε)
  push Not at hr
  have hr' := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr.1)
  have hu' := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hr.2)
  rw [Prod.norm_def,max_lt_iff] at hx₁
  have hm : r₀ x ≤ 1/2 := (lt_min_iff.mp (lt_min_iff.mp hx₁.1).2).1.le
  have hw := (lt_min_iff.mp (lt_min_iff.mp hx₁.2).2).1
  have hu : u₀ x ≤ 1/2 := by unfold u₀; nlinarith [norm_nonneg x.1.2]
  obtain ⟨N,hN,h₁,h₂⟩ := nearest hr' hm
  obtain ⟨p,_,hp⟩ := ha hr' hm hu' hu
  have hy' : ContinuousOn (fun t => (γ t).2) (Ici 0) :=
    fun s hs => (hγ.2 s hs).continuousWithinAt.snd
  have hs := hsmall _ _ hr' (lt_min_iff.mp hx₁.1).1 hu' (hu.trans (by norm_num)) N h₁ h₂ _
    (p N) hy' (fun a b h₀ hab => ⟨_,cut_mem _ hab.le,hp _ hN _ _ h₀ hab⟩) t ht
  simp only [hγ.1] at hs
  rw [Real.norm_eq_abs]
  rw [abs_lt] at hs hy ⊢
  constructor <;> linarith

def sample (N : ℕ) : Point := ((↑(√(2/N:ℝ)),↑(1/N:ℝ)),0)

theorem sample_limit : Tendsto sample atTop (𝓝 0) := by
  have h (a : ℝ) : Tendsto (fun N : ℕ => a / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp (h 2).sqrt
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp (h 1)
  simpa only [Real.sqrt_zero,Complex.ofReal_zero] using! (h₁.prodMk_nhds h₂).prodMk_nhds
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

theorem sample_escape {N : ℕ} (hN : 8 ≤ N) (hactive : active k e N) {γ : ℝ → Point}
    (hγ : ODE.Solves (field k e) (sample N) γ) (hp : Prepared k e C (sample N) γ) :
    ∃ b ≥ 0, π/(3*row N) ≤ |(γ b).2| := by
  have h8 : (8:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hr : r₀ (sample N) = √(2/N:ℝ) := by
    simp [sample,r₀,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  have hw : ‖(sample N).1.2‖ = 1/(N:ℝ) := by
    rw [sample]; simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(N:ℝ))]
  have hs : r₀ (sample N)^2 = 2/(N:ℝ) := by rw [hr,Real.sq_sqrt (by positivity)]
  have hrp : 0 < r₀ (sample N) := by rw [hr]; positivity
  have hr' : r₀ (sample N) ≤ 1/2 := by
    rw [hr,Real.sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ hn).mpr (by linarith)⟩
  have hup : 0 < u₀ (sample N) := by rw [u₀,hw]; positivity
  have hu' : u₀ (sample N) ≤ 1/2 := by
    rw [u₀,hw]
    have hh : 1/(N:ℝ) ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
    nlinarith [show 0 < 1/(N:ℝ) by positivity]
  obtain ⟨p,hp₀,hp'⟩ := hp.2.2 hrp hr' hup hu'
  have hphase : p N = 1 := hp₀ (by rw [hr]; rfl) (by rw [hw]; rfl) N
  have hd : 2/r₀ (sample N)^2 = (N:ℝ) := by rw [hs]; field_simp
  have hω : ω (r₀ (sample N)) N = 0 := by rw [ω,hs]; field_simp; ring
  have hc : 0 < amplitude k e N * r₀ (sample N)^N := by
    rw [amplitude,ite_eq_left hactive]
    positivity
  have hj : 0 < (row N:ℝ) := by exact_mod_cast row_pos N
  have he := hp' N (by rw [hd]; norm_num)
  have hy : ContinuousOn (fun t => (γ t).2) (Ici 0) :=
    fun t ht => (hγ.2 t ht).continuousWithinAt.snd
  refine escape (E := C * (u₀ (sample N)*r₀ (sample N) +
    (1+row N) * (amplitude k e N * r₀ (sample N)^N))) hup hj hc hy (by rw [hγ.1]; rfl) ?_
  intro b hb
  have h := he 0 b le_rfl hb
  rw [hphase,mul_one,hω,cut_zero] at h
  exact h

theorem finite_of_stable
    (prep : ∀ x γ, ODE.Solves (field k e) x γ → Prepared k e C x γ)
    (h : ODE.LS (field k e)) : FiniteRows e := by
  rw [rows k e]
  intro j
  have hj : 0 < ((j+1:ℕ):ℝ) := by positivity
  obtain ⟨δ,hδ,hd⟩ := h (π / (3*((j+1:ℕ):ℝ))) (by positivity)
  have hs := sample_limit.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖(0:Point)‖ < δ))
  obtain ⟨B,hB⟩ := eventually_atTop.mp hs
  apply (Set.finite_Iic (max 8 B)).subset
  rintro N ⟨hN,he⟩
  by_contra hle
  have hl : max 8 B < N := lt_of_not_ge hle
  obtain ⟨⟨γ,hγ⟩,hb⟩ := hd (sample N) (hB N (by omega))
  obtain ⟨b,ht,ha⟩ := sample_escape (by omega) hN hγ (prep _ _ hγ)
  rw [he] at ha
  have hh := (norm_snd_le _).trans_lt (hb γ hγ b ht)
  rw [Real.norm_eq_abs] at hh
  exact hh.not_ge ha

end Stability.Five
