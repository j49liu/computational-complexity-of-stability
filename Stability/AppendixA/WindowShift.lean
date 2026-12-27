import Stability.AppendixA.WindowSlide

/-! Moving the cut by zero, one or two letters places the three binary
letters in one right-hand stream. Reversibility uniquely recovers the split. -/
noncomputable section
namespace Stability.WindowCode
open Panel Transfer Wire Counter.Print.Ordered
open Stream' (cons)

variable {m x n : ℕ} {H : Type} {l r L R : Outer m H} {w : Log m H} {u : Sheet m H}
  {h : Fin 3} {b : Cells}

theorem sheet_inj (e : sheet x n L R = sheet x n l r) : L = l ∧ R = r := by
  unfold sheet store frame at e
  obtain ⟨hl,hr⟩ := Prod.mk.inj e
  exact ⟨hl,(cons_inj (front_injective rfl (cons_inj hr).2).2).2⟩

def shift (m : ℕ) (H : Type) [Fintype H] (h : Fin 3) : Circuit m H :=
  if h = 0 then point _ _
  else if h = 1 then slide m H
  else (slide m H).seq (slide m H) none

variable [Fintype H]

theorem shift_silent : Silent (shift m H h) := by
  fin_cases h
  · intro _ _ _ e
    cases e
  · exact slide_silent
  · exact slide_silent.seq slide_silent

theorem shift_run (x n : ℕ) (b : Cells) (h : Fin 3) (l r : Outer m H) :
    ∃ w, w.length ≤ 6*n+26 ∧
      (shift m H h).Exec (sheet x n (splitTape b h l r).1 (splitTape b h l r).2)
        w (sheet x n l (splitTape b 0 l r).2) := by
  fin_cases h
  · exact ⟨[],Nat.zero_le _,.nil⟩
  · obtain ⟨w,hw,e⟩ := slide_run x n (b 2) l (cons (bit (b 1)) (cons (bit (b 0)) r))
    exact ⟨w,by omega,e⟩
  · obtain ⟨v,hv,f⟩ := slide_run x n (b 1) (cons (bit (b 2)) l) (cons (bit (b 0)) r)
    obtain ⟨w,hw,e⟩ := slide_run x n (b 2) l (cons (bit (b 1)) (cons (bit (b 0)) r))
    refine ⟨_,?_,f.seq e none⟩
    simp only [List.length_append,List.length_cons]
    omega

theorem shift_invert
    (e : (shift m H h).Exec (sheet x n L R) w (sheet x n l (splitTape b 0 l r).2)) :
    (L,R) = splitTape b h l r := by
  obtain ⟨_,_,f⟩ := shift_run x n b h l r
  obtain ⟨hl,hr⟩ := sheet_inj (e.back.unique f.back).2
  exact Prod.ext hl hr

theorem shift_preserves (e : (shift m H h).Exec (sheet x n L R) w u) :
    ∃ l r, u = sheet x n l r := by
  fin_cases h
  · exact ⟨L,R,(point_exec.mp e).2⟩
  · obtain ⟨_,_,_,hu⟩ := slide_invert e
    exact ⟨_,_,hu⟩
  · change ((slide m H).seq (slide m H) none).Exec _ _ _ at e
    obtain ⟨_,_,_,_,f,g⟩ := e.cut
    obtain ⟨_,_,_,rfl⟩ := slide_invert f
    obtain ⟨_,_,_,hu⟩ := slide_invert g
    exact ⟨_,_,hu⟩

end Stability.WindowCode
