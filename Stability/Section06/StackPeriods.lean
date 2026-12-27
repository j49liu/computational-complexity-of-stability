import Stability.Section05.PeriodWords
import Stability.Section04.Stack

/-! ## Exact realization of paths by the period actions

The hypotheses concern abstract affine actions. Passing from a differential
equation to those actions requires the analytic transport calculation. -/
noncomputable section
namespace Stability.Stack
open Period Angle
variable {b : ℕ}

def loops (m : ℕ) : Move b → List Loop
  | .idle => []
  | .cross i d e => Actions.transferWord i m (digit d) (digit e)

variable (a : Actions)

def response (x : Bool → ℝ) := a.code (x true) (x false)

def readback (X : ℝ × ℝ) (i : Bool) := if i then (a.decode X).1 else (a.decode X).2

@[simp] theorem recover (x : Bool → ℝ) : readback a (response a x) = x := by
  funext i
  cases i <;> simp [readback,response,a.decode_code]

@[simp] theorem restore (X : ℝ × ℝ) : response a (readback a X) = X := by
  simp [response, readback, a.code_decode]

theorem response_injective : Function.Injective (response a) :=
  Function.LeftInverse.injective (recover a)

private theorem read_run (m : ℕ) (i : Bool) (d e : Letter b) (X : ℝ × ℝ) :
    let y := readback a (a.run (loops m (.cross i d e)) X)
    y i = pop (rho ^ m) (digit d) (readback a X i) ∧
    y (!i) = push (rho ^ m) (digit e) (readback a X (!i)) := by
  obtain ⟨x,rfl⟩ : ∃ x, response a x = X := ⟨_,restore a X⟩
  cases i <;>
    simp [loops, response, readback, a.transfer_right, a.transfer_left, a.decode_code]

theorem run_port {m : ℕ} {η : ℝ} {x y : ℝ × ℝ} {v : Move b}
    (hx : ∀ i, |readback a x i| ≤ η) (hy : ∀ i, |readback a y i| ≤ η)
    (he : a.run (loops m v) x = y) :
    AtPort (rho ^ m) η v (readback a x) (readback a y) := by
  refine ⟨hx,hy,?_⟩
  subst y
  cases v with
  | idle => rfl
  | cross i d e => exact read_run a m i d e x

theorem run_matches {m : ℕ} {η : ℝ} {x y : ℝ × ℝ} {v : Move b}
    (hη : η < 1 / 2) (hx : ∀ i, |readback a x i| ≤ η) (hy : ∀ i, |readback a y i| ≤ η)
    (he : a.run (loops m v) x = y) :
    Matches v (decode (rho ^ m) η b ∘ readback a x)
      (decode (rho ^ m) η b ∘ readback a y) := by
  have hr : 0 < rho := zero_lt_one.trans one_lt_rho
  exact (run_port a hx hy he).matches (by positivity) hη

theorem run_value {m : ℕ} {x y : Bool → Word b} {v : Move b}
    (hr : 1 < rho ^ m) (h : Matches v x y) :
    a.run (loops m v) (response a (value (rho ^ m) ∘ x)) =
      response a (value (rho ^ m) ∘ y) := by
  have hp := (h.port hr le_rfl).2.2
  cases v with
  | idle =>
    have h' : y = x := h
    subst y
    rfl
  | cross i d e =>
    cases i
    · simp only [Bool.not_false] at hp
      simp only [response,loops,a.transfer_right,← hp.1,← hp.2]
    · simp only [Bool.not_true] at hp
      simp only [response,loops,a.transfer_left,← hp.1,← hp.2]

/-- One exponent works for all sets of vertices and all prescribed labelled
edges. In particular this covers one-sided and two-sided paths. -/
theorem paths (b : ℕ) {η : ℝ} (hη : 0 < η) (hs : η < 1/2) :
    ∃ m : ℕ, 1000 < rho ^ m ∧
    ∀ {I : Type} (edge : I → Move b → I → Prop) (r : ℝ), η/10 ≤ r → r ≤ η →
      ((∃ w : I → Bool → Word b, ∀ i v j, edge i v j → Matches v (w i) (w j)) ↔
        ∃ X : I → ℝ × ℝ, (∀ i k, |readback a (X i) k| < r) ∧
          ∀ i v j, edge i v j → a.run (loops m v) (X i) = X j) := by
  obtain ⟨m,hr,hm⟩ := exists_base ((b:ℝ)+1) η hη
  have hR : 1 < rho ^ m := by linarith
  refine ⟨m,hr,?_⟩
  intro I edge r hr₁ hr₂
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨fun i => response a (value (rho ^ m) ∘ w i),fun i k => ?_,
      fun i v j h => run_value a hR (hw i v j h)⟩
    rw [recover]
    exact (value_bound hR _).trans_lt (hm.trans_le hr₁)
  rintro ⟨X,hX,ht⟩
  exact ⟨fun i => decode (rho ^ m) η b ∘ readback a (X i),fun i v j h =>
    run_matches a hs (fun k => (hX i k).le.trans hr₂)
      (fun k => (hX j k).le.trans hr₂) (ht i v j h)⟩

end Stability.Stack
