import Stability.AppendixA.PanelProjection

/-! One width works for the device, the preparation, both sweeps
and the inverse. All smaller successful computations fit as well. -/
namespace Stability.Panel
open Transfer Wire Unary


variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

variable {Q : Type} [Fintype Q] {d : Device m Q H} {i : Bool} {t : ℕ}

def cost (t j n : ℕ) := 2*((t+(5*j+6))*(2*n+2)+2*n+6)+2

theorem replay (h : d.Executes t (start m H x) (visible m H x j))
    (hn : x+2+t+(5*j+6) ≤ n) (l r : Outer m H) (i : Bool) :
    ∃ a, a.length ≤ cost t j n ∧ (display d i).Exec (sheet x n l r) a (sheet x n l r) := by
  have hx : Fits (x+2) (start m H x) := (start_fits ..).mpr (by omega)
  have hn' : x+2+t ≤ n := by omega
  obtain ⟨hz,_,_,_⟩ := implement h hx (show x+2+t ≤ x+2+t from le_rfl) l r
  obtain ⟨_,a,ha,ha'⟩ := implement h hx hn' l r
  obtain ⟨hy,b,hb,hb'⟩ := implement (prepared x j) hz hn l r
  obtain ⟨k,hk,hk'⟩ := Sweep.replay hy l r
  have hw := ((ha'.seq hb' none).seq hk' none).visit i
  refine ⟨_,?_,hw⟩
  rw [report_length,cost,add_mul]
  simp only [List.length_append,List.length_cons]
  omega

theorem replace {n : ℕ} (h : d.Executes t (start m H x) (start m H y))
    (hn : x+2+t ≤ n) (l r : Outer m H) :
    ∃ a, a.length ≤ t*(2*n+2) ∧ (machine d).Exec (sheet x n l r) a (sheet y n l r) :=
  (implement h ((start_fits ..).mpr (by omega)) hn l r).2


end Stability.Panel

