import Stability.AppendixA.PanelDigits

/-! The complete sweep freshly writes both sentinels and every
common digit. Earlier transfers and the initial tails are unrestricted. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


namespace Sweep
variable {m k n x y j b : ℕ} {H : Type} {w a : Log m H}
  (f : Symbol m H → Stack.Letter b) (s : Stack.Memory)

def outer (x : ℕ) (d : List ℕ) :=
  List.replicate x (digit f unitCol) ++ digit f floor :: d

theorem strip (x j k : ℕ) (d : List ℕ) :
    (((body x j k).reverse.map (digit f) ++ d).drop k).drop (j+1) =
      List.replicate j (digit f unitCol) ++ digit f mark :: outer f x d := by
  simp only [body,tail,outer,List.reverse_cons,List.reverse_append,List.reverse_replicate,
    List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.append_assoc,List.cons_append,
    List.nil_append]
  rw [List.drop_left' (List.length_replicate ..),← List.drop_drop,List.drop_left' (List.length_replicate ..)]
  rfl

def turn : Log m H := [right .right,left .right]

theorem final_left (x j k : ℕ) :
    emit f s (log x j k) false =
      List.replicate j (digit f unitCol) ++ digit f mark ::
        outer f x (numeral f .left :: s false) := by
  have ht (t : Stack.Memory) : emit f t turn false = t false := rfl
  let t := Stack.update s (.cross true (f .left) (f .left))
  change emit f t (pass (body x j k) ++ (turn ++ (back (List.replicate k gap) ++ code j))) false = _
  rw [emit_append,emit_append,emit_append,code_left,back_left,ht,pass_left,List.length_replicate,strip]
  rfl

theorem final_right (x j k : ℕ) :
    ∃ l, emit f s (log x j k) true =
      List.replicate j (digit f unitCol) ++ digit f gap :: l := by
  let t := Stack.update s (.cross true (f .left) (f .left))
  change ∃ l, emit f t (pass (body x j k) ++ (turn ++ (back (List.replicate k gap) ++ code j))) true = _
  rw [emit_append,emit_append,emit_append,code_right]
  exact ⟨_,rfl⟩

theorem sentinels (hf : Numbered f) (x j k : ℕ) (a : Log m H) :
    Stack.Sentinels (moves f (a ++ log x j k)) j := by
  let t := Stack.written (moves f a)
  have e : Stack.written (moves f (a ++ log x j k)) = emit f t (log x j k) := by
    rw [moves_append,Stack.written,List.foldl_append]
    rfl
  obtain ⟨l,hl⟩ := final_right f t x j k
  refine ⟨List.replicate j (digit f unitCol),l,outer f x (numeral f .left :: t false),
    List.length_replicate ..,?_,?_⟩
  · rw [e,hl,hf.1,List.append_assoc]; rfl
  rw [e,final_left,hf.2,List.append_assoc]; rfl

end Sweep


end Stability.Panel
