import Stability.AppendixA.PanelSweepWord

/-! The prepared frame has a complete display in time linear in its width. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


namespace Sweep
variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

theorem columns (x j k : ℕ) :
    Transfer.columns (tracks (block m H (written x j))) ((written x j).length+k+1) =
      body x j k := by
  rw [block_columns]
  simp [written,ticks,body,tail,unitCol,mark]

theorem code_length (m j : ℕ) (H : Type) : (code (m := m) (H := H) j).length = j+1 := by
  cases j <;> simp [code,back]

theorem log_length (m x j k : ℕ) (H : Type) :
    (log (m := m) (H := H) x j k).length ≤ 2*((written x j).length+k+1)+4 := by
  simp only [log,pass,back,body,tail,written,ticks,List.length_cons,List.length_append,
    List.length_map,List.length_replicate,code_length]
  omega

theorem log_quiet (x j k : ℕ) : Quiet (log (m := m) (H := H) x j k) := by
  obtain ⟨l⟩ : Nonempty (Outer m H) := ⟨fun _ => .left⟩
  exact (plain m H).silent.quiet (traverse x j k l l)

theorem replay (h : Fits n (block m H (written x j))) (l r : Outer m H) :
    ∃ k, (log (m := m) (H := H) x j k).length ≤ 2*n+4 ∧
      (write m H).Exec (store (block m H (written x j)) n l r) (log x j k) (showAt x j k l r) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    (show (written x j).length + 1 ≤ n from ((block_fits _ _ _ _).mp h).le)
  rw [show n = (written x j).length+k+1 by omega]
  refine ⟨k,log_length ..,?_⟩
  rw [store,columns]
  exact traverse .. 

end Sweep


end Stability.Panel

