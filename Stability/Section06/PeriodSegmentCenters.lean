import Stability.Section06.PeriodSegmentWirePorts
import Stability.Section06.PeriodTubeSlab

/-! # Centers and oriented collars for the stack ports -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}


def focus (R : ℝ) : Move b → E
  | .idle => 0
  | .cross i d _ => fun k => if k = index i then digit d / R else 0

def ratio (R : ℝ) : Move b → E
  | .idle => fun _ => 1
  | .cross i _ _ => fun k => if k = index i then R else R⁻¹

theorem ratio_pos (hR : 1 < R) (e : Move b) (k : Fin 2) : 0 < ratio R e k := by
  have hp : 0 < R := by linarith
  cases e <;> simp only [ratio]
  · exact zero_lt_one
  split <;> positivity

theorem centered (hR : 1 < R) (e : Move b) (x : E) :
    act R e x = fun k => focus R (reverse e) k + ratio R e k * (x k - focus R e k) := by
  have hr : R ≠ 0 := by linarith
  cases e with
  | idle => funext k; simp [act,reverse,focus,ratio]
  | cross i d a =>
    funext k
    cases i <;> fin_cases k <;> simp [reverse,focus,ratio,act,index,pop,push] <;>
      field_simp <;> ring

theorem act_focus (hR : 1 < R) (e : Move b) :
    act R e (focus R e) = focus R (reverse e) := by
  rw [centered hR]
  simp

theorem Width.focus_bound (h : Width b R η) (e : Move b) : ‖focus R e‖ < η/2 := by
  have hr : 0 < R := by linarith [h.large]
  have hp : 0 < η/2 := by linarith [h.positive]
  cases e with
  | idle => simpa [focus] using hp
  | cross i d a =>
    apply (pi_norm_lt_iff hp).mpr
    intro k
    simp only [focus]
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hd : (digit d:ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast (show digit d ≤ b+1 from d.isLt)
      have hl := (div_le_iff₀ (sub_pos.mpr h.large)).mp h.alphabet
      rw [div_lt_iff₀ hr]
      nlinarith [h.positive]
    simpa using hp

theorem Width.focus_mem (h : Width b R η) (e : Move b) : focus R e ∈ port R η e :=
  ⟨h.focus_bound e,by rw [act_focus h.large]; exact h.focus_bound _⟩

variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}

def siteCenter (l : p.Q ↪ ℕ) (i : p.Q) (x : E) : E := ![(l i:ℝ)+x 0,x 1]

theorem siteCenter_inj (hη : η < 1/2) {l : p.Q ↪ ℕ} {i j : p.Q} {x y : E}
    (hx : ‖x‖ < η/2) (hy : ‖y‖ < η/2) (he : siteCenter l i x = siteCenter l j y) :
    i = j ∧ x = y := by
  have he₀ : (l i:ℝ)+x 0 = (l j:ℝ)+y 0 := congrFun he 0
  have hb {z : E} (hz : ‖z‖ < η/2) : -η/2 < z 0 ∧ z 0 < η/2 := by
    rw [neg_div]
    exact abs_lt.mp ((norm_le_pi_norm z 0).trans_lt hz)
  have h₀ : l i < l j + 1 := by
    exact_mod_cast (show (l i:ℝ) < l j + 1 by linarith [hb hx,hb hy])
  have h₁ : l j < l i + 1 := by
    exact_mod_cast (show (l j:ℝ) < l i + 1 by linarith [hb hx,hb hy])
  have hi : i = j := l.injective (by omega)
  subst j
  refine ⟨rfl,?_⟩
  funext k
  fin_cases k
  · exact add_left_cancel he₀
  · exact congrFun he 1

def entryCenter (l : p.Q ↪ ℕ) (R : ℝ) (f : Transfer.Letter I A ≃ Letter b) (j : WireEdge p) :=
  siteCenter l j.dst (focus R (reverse ((wireGraph p f).action j)))

def exitCenter (l : p.Q ↪ ℕ) (R : ℝ) (f : Transfer.Letter I A ≃ Letter b) (j : WireEdge p) :=
  siteCenter l j.src (focus R ((wireGraph p f).action j))

theorem exitCenter_injective (l : p.Q ↪ ℕ) (f : Transfer.Letter I A ≃ Letter b) (h : Width b R η) :
    Function.Injective (exitCenter l R f) := by
  intro i j he
  obtain ⟨hs,hx⟩ := siteCenter_inj h.thin (h.focus_bound _) (h.focus_bound _) he
  by_contra hn
  apply disjoint_left.mp (wire_exits (R := R) f h.thin hs hn) (subset_closure (h.focus_mem _))
  rw [hx]
  exact subset_closure (h.focus_mem _)

theorem entryCenter_injective (l : p.Q ↪ ℕ) (f : Transfer.Letter I A ≃ Letter b) (h : Width b R η) :
    Function.Injective (entryCenter l R f) := by
  intro i j he
  obtain ⟨hs,hx⟩ := siteCenter_inj h.thin (h.focus_bound _) (h.focus_bound _) he
  by_contra hn
  have hd := wire_entrances f h.thin h.large hs hn
  rw [arrival h.large,arrival h.large] at hd
  apply disjoint_left.mp hd (subset_closure (h.focus_mem _))
  rw [hx]
  exact subset_closure (h.focus_mem _)

end Stability.Period.Routing.Chart.Segment
