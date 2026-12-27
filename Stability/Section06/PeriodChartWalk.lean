import Stability.Section06.PeriodChartTracking

/-! # Recovering a stack move from actual traversals

Only the smooth prescribed map is required to follow the loop
parametrizations. The clock on an individual loop may stop or reverse.
The recovered affine response on the polynomial field follows the
word exactly, including the empty word on the idle pieces. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Stability.Stack
open Pull (Param System)

namespace Realized

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {r q : ℝ} (n : Realized d K T L) (p : U → Z) (s : System r q)

/-- A finite subdivision of a prescribed traversal, allowing collars
at any point. A single trace may also cover several loops through a
fixed-endpoint deformation of the prescribed map. -/
inductive Walk : U → List Loop → U → Prop where
  | pause {γ : ℝ → U} : n.Arc γ → (∀ t ∈ Picard.I, p (γ t) = p (γ 0)) →
      Walk (γ 0) [] (γ 1)
  | loop {γ : ℝ → U} (i : Loop) (τ : ℝ → ℝ) :
      n.Arc γ → (∀ t ∈ Picard.I, ContDiffAt ℝ 1 τ t) → MapsTo τ Picard.I Picard.I →
      τ 0 = 0 → τ 1 = 1 → Pull.Param.Same (coords (p ∘ γ)) ((s.paths i).comp τ) →
      Walk (γ 0) [i] (γ 1)
  | word {γ : ℝ → U} (w : List Loop) :
      n.Arc γ → Pull.Param.Homotopic (w.map s.paths) [coords (p ∘ γ)] →
      Walk (γ 0) w (γ 1)
  | append {x y z : U} {a b : List Loop} :
      Walk x a y → Walk y b z → Walk x (a ++ b) z

variable {n p s} {x y : U} {w : List Loop}

theorem Walk.exact (h : n.Walk p s x w y) (ht : n.Tracks p) :
    s.actions.run w (n.recovered p x) = n.recovered p y := by
  induction h with
  | pause ha he => exact ht.frozen ha he
  | loop i τ ha hτ hm h₀ h₁ he => exact (ht.symbol ha s i τ hτ hm h₀ h₁ he).symm
  | word w ha he => exact ((s.homotopic w he _ _).mp ⟨_,ht.exact ha,rfl⟩).symm
  | append _ _ ih hj => rw [Actions.run_append,ih,hj]

def codes (n : Realized d K T L) (p : U → Z) (a : Actions) (x : U) :=
  readback a (n.recovered p x)

theorem Walk.matches {b m : ℕ} {η : ℝ} {e : Move b}
    (h : n.Walk p s x (loops m e) y) (ht : n.Tracks p)
    (hη : η < 1/2) (hx : ∀ i, |n.codes p s.actions x i| ≤ η)
    (hy : ∀ i, |n.codes p s.actions y i| ≤ η) :
    Matches e (decode (rho^m) η b ∘ n.codes p s.actions x)
      (decode (rho^m) η b ∘ n.codes p s.actions y) :=
  run_matches s.actions hη hx hy (h.exact ht)

theorem Walk.encode {b m : ℕ} {e : Move b} {u v : Bool → Word b}
    (h : n.Walk p s x (loops m e) y) (ht : n.Tracks p)
    (hr : 1 < rho ^ m) (hm : Matches e u v)
    (hu : n.codes p s.actions x = value (rho^m) ∘ u) :
    n.codes p s.actions y = value (rho^m) ∘ v := by
  have he : n.recovered p x = Stack.response s.actions (value (rho^m) ∘ u) := by
    rw [← hu,codes,Stack.restore]
  rw [codes,← h.exact ht,he,run_value _ hr hm,recover]

theorem Tracks.display (h : n.Tracks p) (a : Actions) (hx : x ∈ K)
    (hu : p x .angle = 0) (hv : p x .base = 1) (hz : read L x = 0)
    (hp : 0 < n.F x .base) {ρ u v : ℝ} {w : List ℕ}
    (h₁ : n.codes p a x true = Angle.encode ρ (w ++ [1]) u)
    (h₂ : n.codes p a x false = Angle.encode ρ (w ++ [2]) v) :
    n.Display a ρ w u v x := by
  have hq := h.fit _ hx
  have hi : Inspection (short (p x) (n.F x)) := by
    refine ⟨hq.path,?_,?_,?_⟩
    · intro t _
      simp [short,coords,restore,line,hu,n.plane _ hz]
    · intro t ht
      change 0 < line (p x) (n.F x) t .base
      simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,mul_one]
      rcases ht.1.eq_or_lt with ht'|ht'
      · rw [← ht']; simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos ht' hp)
    · simpa [short,coords,restore] using hv
  have hr : n.Reads a [short (p x) (n.F x)] x (n.codes p a x true,n.codes p a x false) :=
    h.readback a hx
  rw [h₁,h₂] at hr
  exact ⟨_,_,hi,by simp [short,coords,restore],.refl _,hr⟩

end Realized
end Stability.Period.Routing.Chart
