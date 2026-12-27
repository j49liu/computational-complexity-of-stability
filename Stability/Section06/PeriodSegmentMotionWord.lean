import Stability.Section06.PeriodSegmentMotionClock

/-! Concatenate the prescribed loops and their transported responses.
Neighboring formulas agree on an open collar, so the same formula
holds on a neighborhood of every junction. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Set Topology Real Pull
open Stability.Period.Section (E)

variable {x y : ℝ} (s : System x y)

def basepoint (x y : ℝ) : Z
  | .angle => 0
  | .base => 1
  | .radius₁ => x
  | .radius₂ => y
  | .ordinate₁ => Pull.height 1 x
  | .ordinate₂ => Pull.height 4 y

theorem at_ref {q : Param ℝ} {t : ℝ} (h : q.atRef x y t) :
    chart q t = basepoint x y := by
  obtain ⟨hu,hv,hr,hy,hR,hY⟩ := h
  funext i
  cases i <;> simp [chart,basepoint,hu,hv,hr,hy,hR,hY]

@[simp] theorem loop_zero (i : Loop) : loop s i 0 = basepoint x y :=
  at_ref (s.based i).start

@[simp] theorem loop_one (i : Loop) : loop s i 1 = basepoint x y :=
  at_ref (s.based i).finish

theorem base_valid (s : System x y) :
    OnCurves (basepoint x y) ∧ basepoint x y ∈ Surface := by
  rw [← loop_zero s .base]
  have h := (s.based .base).path 0 (left_mem_Icc.mpr zero_le_one)
  exact ⟨⟨by simpa [loop,chart,Pull.k] using h.one,h.four⟩,h.pos⟩

abbrev Stage := Z × (E ≃ ℝ × ℝ)

def stop (w : List Loop) : Stage := (basepoint x y,after s w)

def play (l : List Loop) (i : Loop) (u : ℝ) : Stage :=
  (loop s i u,step s i (after s l) u)

@[simp] theorem play_zero (l : List Loop) (i : Loop) : play s l i 0 = stop s l := by
  simp [play,stop]

@[simp] theorem play_one (l : List Loop) (i : Loop) : play s l i 1 = stop s (l ++ [i]) := by
  simp [play,stop]

def slot (l : List Loop) (u : ℝ) :=
  smoothTransition (2*(u - l.length)-1/2)

theorem concatenate (w : List Loop) :
    ∃ F : ℝ → Stage, (∀ u ≤ 1/4, F u = stop s []) ∧
      (∀ u ≥ (w.length:ℝ)-1/4, F u = stop s w) ∧
      ∀ (l : List Loop) i r, w = l ++ i :: r →
        ∀ u ∈ Ioo ((l.length:ℝ)-1/4) (l.length+1+1/4),
          F u = play s l i (slot l u) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => stop s [],fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro l i r h
    simp at h
  | append_singleton w i ih =>
    obtain ⟨F,h₀,h₁,hf⟩ := ih
    let g (u : ℝ) := play s w i (slot w u)
    let H (u : ℝ) := if u < w.length then F u else g u
    have he (u : ℝ) (hu : u ≤ (w.length:ℝ)+1/4) : g u = stop s w := by
      unfold g
      rw [slot,smoothTransition.zero_of_nonpos (by linarith),play_zero]
    have hleft (u : ℝ) (hu : u ≤ (w.length:ℝ)+1/4) : H u = F u := by
      unfold H
      split
      · rfl
      rw [he u hu,h₁ u (by linarith)]
    have hright (u : ℝ) (hu : (w.length:ℝ)-1/4 ≤ u) : H u = g u := by
      unfold H
      split
      · rw [he u (by linarith),h₁ u hu]
      rfl
    refine ⟨H,fun u hu => (hleft u (by linarith [Nat.cast_nonneg (α := ℝ) w.length])).trans
      (h₀ u hu),?_,?_⟩
    · intro u hu
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hu
      rw [hright u (by linarith)]
      unfold g
      rw [slot,smoothTransition.one_of_one_le (by linarith),play_one]
    · intro l j r h u hu
      cases r using List.reverseRecOn with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp h
        exact hright u hu.1.le
      | append_singleton r k =>
        rw [← List.cons_append,← List.append_assoc] at h
        obtain ⟨hw,_⟩ := List.append_singleton_inj.mp h
        have hl : (l.length:ℝ)+1 ≤ w.length := by
          exact_mod_cast (show l.length + 1 ≤ w.length by rw [hw]; simp)
        exact (hleft u (by linarith [hu.2])).trans (hf l j r hw u hu)

def word (w : List Loop) (t : ℝ) : Stage := (concatenate s w).choose (scale w t)

theorem word_start (w : List Loop) {t : ℝ} (ht : t ≤ 1/4) : word s w t = stop s [] :=
  (concatenate s w).choose_spec.1 _ (by linarith [scale_before (w := w) ht])

theorem word_finish (w : List Loop) {t : ℝ} (ht : 3/4 ≤ t) : word s w t = stop s w :=
  (concatenate s w).choose_spec.2.1 _ (by linarith [scale_after (w := w) ht])

theorem word_piece {w l : List Loop} {i : Loop} {r : List Loop}
    (hw : w = l ++ i :: r) {t : ℝ}
    (ht : scale w t ∈ Ioo ((l.length:ℝ)-1/4) (l.length+1+1/4)) :
    word s w t = play s l i (clock w l t) :=
  (concatenate s w).choose_spec.2.2 _ _ _ hw _ ht

end Stability.Period.Routing.Chart.Tube.Motion
