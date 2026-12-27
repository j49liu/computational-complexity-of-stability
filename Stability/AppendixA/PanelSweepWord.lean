import Stability.AppendixA.PanelSweep

/-! The word actually written on the return sweep. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


namespace Sweep
variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

theorem advance (xs : List (Column m H)) (l r : Outer m H) :
    Route m H .out (l,front xs r) (pass xs) .out (front xs.reverse l,r) := by
  induction xs generalizing l with
  | nil => exact .nil
  | cons c xs ih =>
    rw [List.reverse_cons,front_append]
    exact .cons (.mk (.pass _)) .right (ih _)

theorem withdraw {q : Phase} {c : Column m H} (h : Edge q (.cross false (.col c) (.col c)) q)
    (k : ℕ) (l r : Outer m H) :
    Route m H q (front (List.replicate k c) l,r) (back (List.replicate k c))
      q (l,front (List.replicate k c) r) := by
  induction k generalizing r with
  | zero => exact .nil
  | succ k ih =>
    have e : front (List.replicate (k+1) c) r = front (List.replicate k c) (cons (.col c) r) := by
      rw [List.replicate_succ',front_append]; rfl
    rw [e,List.replicate_succ]
    exact .cons (.mk h) .left (ih _)

theorem write_word (j : ℕ) (l r : Outer m H) :
    Route m H .spare (fill j (cons (.col mark) l),r) (code j)
      .done (l,fill j (cons (.col gap) r)) := by
  cases j with
  | zero => exact .cons (.mk .empty) .left .nil
  | succ j =>
    rw [fill_succ,fill_succ,code]
    have h := withdraw .unit j (cons (.col mark) l) (cons (.col gap) r)
    exact .cons (.mk .first) .left (h.append (.cons (.mk .tag) .left .nil))

def base (x : ℕ) (l : Outer m H) := fill x (cons (.col floor) (cons .left l))

def showAt (x j k : ℕ) (l r : Outer m H) : Sheet m H :=
  (fill j (cons (.col mark) (base x l)),fill j (cons (.col gap) (gaps k (cons .right r))))

theorem traverse (x j k : ℕ) (l r : Outer m H) :
    (write m H).Exec (frame (body x j k) l r) (log x j k) (showAt x j k l r) := by
  have ha := advance (body x j k) (cons .left l) (cons .right r)
  have hd : front (body x j k).reverse (cons .left l) =
      gaps k (fill j (cons (.col mark) (fill j (cons (.col mark) (base x l))))) := by
    simp only [body,tail,List.reverse_cons,List.reverse_append,List.reverse_replicate,
      front_append,front,fill,gaps,base]
  rw [hd] at ha
  have hb := withdraw .gap k (fill j (cons (.col mark) (fill j (cons (.col mark) (base x l)))))
    (cons .right r)
  have hc := write_word j (fill j (cons (.col mark) (base x l))) (gaps k (cons .right r))
  change Route m H .start _ _ .done _
  exact .cons (.mk .open) .right (ha.append (.cons (.mk .endmark) .right
    (.cons (.mk .turn) .left (hb.append hc))))

end Sweep


end Stability.Panel

