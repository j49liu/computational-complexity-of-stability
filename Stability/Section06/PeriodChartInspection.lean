import Stability.Section06.PeriodChartTransport
import Stability.Section06.PeriodDisplay

/-! # Reading the calibrated polynomial at inspection sections -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross
open Pull (Param)

structure Inspection (p : Param ℝ) : Prop where
  path : p.path
  zero : ∀ t ∈ Law.segment, p.u t = 0
  pos : ∀ t ∈ Law.segment, 0 < p.V t
  one : p.V 0 = 1

theorem Inspection.vertical {p : Param ℝ} (h : Inspection p) {X Y : ℝ → ℝ}
    (hs : Law.Solves (p.law 1) X Y) :
    ∀ t ∈ Law.segment, HasDerivAt Y (Y t * deriv p.V t / (4*p.V t)) t := by
  intro t ht
  have hp := h.pos t ht
  convert (hs t ht).2 using 1
  simp only [Pull.Param.law,Law.row₂,Law.lin₂,Pull.m,Pull.Q,Pull.a,Extension.second,
    Pull.h,Extension.H,h.zero t ht,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    mul_zero,zero_mul,add_zero,zero_div,Pull.D,deriv]
  field_simp
  ring

namespace Realized
variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    (n : Realized d K T L)

/-- The connector in the inspection plane can be any deformation
of the prefix used to recover the true pair. -/
def Display (a : Actions) (ρ : ℝ) (w : List ℕ) (u v : ℝ) (x : U) :=
  ∃ (P : List (Param ℝ)) (p : Param ℝ), Inspection p ∧ p.V 1 = n.F x .base ∧
    Pull.Param.Deform P [p] ∧
    n.Reads a P x (Angle.encode ρ (w ++ [1]) u,Angle.encode ρ (w ++ [2]) v)

def gauge (c : ℚ) : Poly := MvPolynomial.C c * n.Y

theorem gauge_read (c : ℚ) (x : U) : read (n.gauge c) x = (c:ℝ) * read n.Y x := by
  simp [gauge,read]

theorem calibrated (a : Actions) {δ η : ℝ} (hd : 0 < δ) (hd' : δ < 1/100)
    (hη : η < δ/1000) :
    ∃ (c : ℚ) (τ : ℝ), 0 < τ ∧
      ∀ {ρ u v : ℝ} (w : List ℕ) {x : U}, 0 < ρ → |u| ≤ η → |v| ≤ η →
      n.Display a ρ w u v x → |n.F x .base - 1| < τ →
      |read (n.gauge c) x / Angle.scale 1 ρ w.length - 1| < δ/40 := by
  obtain ⟨c,τ,hτ,h⟩ := a.display_prefix hd hd' hη
  refine ⟨c,τ,hτ,?_⟩
  rintro ρ u v w x hρ hu hv ⟨P,p,hp,he,hd,hr⟩ hx
  have hh := (hd.invariant _ _).mp hr
  rw [Pull.Param.travel_cons] at hh
  obtain ⟨z,⟨X,Y,h₀,h₁,hs⟩,hz⟩ := hh
  change n.response x = z at hz
  have hy : Y 1 = read n.Y x := congrArg Prod.snd (h₁.trans hz.symm)
  rw [gauge_read,← hy]
  exact h w hρ hu hv
    (fun t ht => ⟨hp.pos _ ht,(hp.path _ ht).V.differentiableAt one_ne_zero⟩)
    hp.one (hp.vertical hs) (congrArg Prod.snd h₀) (by rwa [he])

end Realized
end Stability.Period.Routing.Chart
