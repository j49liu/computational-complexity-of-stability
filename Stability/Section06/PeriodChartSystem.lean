import Stability.Section06.PeriodChartTransfer
import Stability.Section05.PeriodSplit

/-! # Decoding the six actual period paths and their subdivisions

Use the single system supplied by the geometric construction for
both the affine code and every occurrence of an oriented loop. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Stability.Stack
open Pull (Param System)
open Pull.Param (travel Homotopic)

variable {r q : ℝ} (s : System r q) {b m : ℕ} {W : List (Param ℝ)}

theorem six (i : Loop) (x y : ℝ × ℝ) :
    travel [s.paths i] x y ↔ y = s.actions.step x i := by
  simpa only [List.map_singleton,Actions.run,List.foldl_cons,List.foldl_nil] using
    s.run [i] x y

theorem decode_edge {η : ℝ} {x y : Bool → ℝ} {e : Move b}
    (hη : η < 1/2) (hx : ∀ i, |x i| ≤ η) (hy : ∀ i, |y i| ≤ η)
    (hw : Homotopic ((loops m e).map s.paths) W)
    (ht : travel W (response s.actions x) (response s.actions y)) :
    Matches e (decode (rho^m) η b ∘ x) (decode (rho^m) η b ∘ y) := by
  have he := ((s.homotopic _ hw _ _).mp ht).symm
  simpa only [recover] using run_matches s.actions hη (by simpa only [recover] using hx)
    (by simpa only [recover] using hy) he

theorem encode_edge {x y : Bool → Word b} {e : Move b}
    (hr : 1 < rho^m) (h : Matches e x y)
    (hw : Homotopic ((loops m e).map s.paths) W) :
    travel W (response s.actions (value (rho^m) ∘ x)) (response s.actions (value (rho^m) ∘ y)) :=
  (s.homotopic _ hw _ _).mpr (run_value s.actions hr h).symm

theorem smooth_words (b : ℕ) {η : ℝ} (hη : 0 < η) (hs : η < 1/2) :
    ∃ m : ℕ, 1000 < rho^m ∧
    ∀ {I : Type} (edge : I → Move b → I → Prop) (d : ℝ), η/10 ≤ d → d ≤ η →
      ((∃ w : I → Bool → Word b, ∀ i v j, edge i v j → Matches v (w i) (w j)) ↔
        ∃ X : I → ℝ × ℝ, (∀ i k, |readback s.actions (X i) k| < d) ∧
          ∀ i v j, edge i v j → ∀ W, Homotopic ((loops m v).map s.paths) W →
            travel W (X i) (X j)) := by
  obtain ⟨m,hm,h⟩ := paths s.actions b hη hs
  refine ⟨m,hm,?_⟩
  intro I edge d hd h'
  rw [h edge d hd h']
  refine exists_congr fun X => and_congr Iff.rfl ?_
  exact ⟨fun f i v j he _ hw => (s.homotopic _ hw _ _).mpr (f i v j he).symm,
    fun f i v j he => ((s.run _ _ _).mp (f i v j he _ (.grid (.refl _)))).symm⟩

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K T L} {P Q : List (Param ℝ)} {γ : ℝ → U}
    {u v : ℝ × ℝ}

theorem run_transfer {w : List Loop} (hx : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (c : ℝ → ℝ) (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (hq : ∀ f ∈ Q, f.path)
    (hd : Homotopic (P ++ [n.trace γ]) (w.map s.paths ++ Q))
    (hu : n.Reads s.actions P (γ 0) u) (hv : n.Reads s.actions Q (γ 1) v) :
    s.actions.run w (s.actions.code u.1 u.2) = s.actions.code v.1 v.2 :=
  ((s.run w _ _).mp (cancel_arrival hq ((hd.invariant _ _).mp
    ((Pull.Param.travel_append _ _ _ _).mpr ⟨_,hu,n.travel_trace hx c hγ⟩)) hv)).symm

theorem decode_transfer {η : ℝ} {x y : Bool → ℝ} {e : Move b}
    (hη : η < 1/2) (hx : ∀ i, |x i| ≤ η) (hy : ∀ i, |y i| ≤ η)
    (hV : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (c : ℝ → ℝ) (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (hq : ∀ f ∈ Q, f.path)
    (hd : Homotopic (P ++ [n.trace γ]) ((loops m e).map s.paths ++ Q))
    (hu : n.Reads s.actions P (γ 0) (x true,x false))
    (hv : n.Reads s.actions Q (γ 1) (y true,y false)) :
    Matches e (decode (rho^m) η b ∘ x) (decode (rho^m) η b ∘ y) := by
  apply decode_edge s hη hx hy (.grid (.refl _))
  exact (s.run _ _ _).mpr (run_transfer s hV c hγ hq hd hu hv).symm

end Stability.Period.Routing.Chart
