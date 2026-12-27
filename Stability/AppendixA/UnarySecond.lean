import Stability.AppendixA.UnaryDisplay

/-! # Computing the second length without a clock oracle -/
namespace Stability.Unary
open Logical Logical.Algorithm Counter Counter.Print Function

def PairReady {Q : Type} {m : ℕ} (a : Budget) (u : Algo Q m) :=
  ∀ x, ∃ t ≤ (m+1)*(2*a.val x+4), u.Runs t (store m (loaded x))
    (store m (update (update (fun _ => 0) 1 (index x)) 0 (scale x)))

theorem second_display {Q : Type} {m : ℕ} (hm : 1 ≤ m) {a : Budget} {u : Algo Q (m+1)}
    [Fintype Q] (hu : PairReady a u) (w : Budget) :
    ∀ {R : Type} [Fintype R] {K : ℕ} {v : Algo R (m+1)}, Budget.Prints w.padded 2 K v →
    ∃ (Z : Type) (_ : Fintype Z) (z : Algo Z (m+1)), ∀ x j n b, x = label j n b →
      a.val x ≤ Padding.clock w.cost j n →
      ∃ t ≤ (6*(m+2)+K+8)*(Padding.clock w.cost j n+1),
        z.Computes (ports m) (input m x) (input m (j+Padding.clock w.cost j n)) t := by
  intro R hR K v hv
  let i : Fin (m+1) := 0
  let k : Fin (m+1) := ⟨1,by omega⟩
  let z := (u.seq v).seq (loop k (addOne i))
  refine ⟨_,?_,z,?_⟩
  · infer_instance
  rintro x j n b rfl hx
  let s : Bank := update (fun _ => 0) 1 j
  have hclear : Budget.Clear 2 s := fun l hl => update_of_ne (show l ≠ 1 by omega) _ _
  obtain ⟨t,ht,hr⟩ := hu (label j n b)
  rw [index_label,scale_label] at hr
  obtain ⟨l,hl,hs⟩ := hv s hclear (j+n)
  rw [← w.clock_eq] at hl hs
  let T := Padding.clock w.cost j n
  have hT : j+n+10 < T := Padding.clock_large w.cost _ _
  let r := update s 0 T
  have hp := pour_run k.isLt i.isLt (show k.val ≠ i.val from one_ne_zero) r
  change (loop k (addOne i)).Runs (3*r 1+3) (store (m+1) r)
    (store (m+1) (spread 1 (digit 0) r)) at hp
  rw [show r 1 = j by simp [r,s]] at hp
  have hq := (hr.seq hs).seq hp
  refine ⟨3*j+3+1+(l+1+t),?_,store (m+1) (spread 1 (digit 0) r),?_,?_⟩
  · change 3*j+3+1+(l+1+t) ≤ (6*(m+2)+K+8)*(T+1)
    have hw := Nat.mul_le_mul_left (m+2) (show 2*a.val (label j n b)+4 ≤ 6*(T+1) by omega)
    change l + K*(j+n) ≤ K*T at hl
    rw [show (m+2)*(6*(T+1)) = 6*(m+2)*(T+1) by ring] at hw
    have ht' := ht.trans hw
    rw [add_mul,add_mul,Nat.mul_succ K]
    omega
  · rw [input_store]
    exact hq
  · intro a ha
    obtain rfl : a = 0 := by simpa [ports] using ha
    simp [store,spread,r,s,digit,T,input,add_comm]

end Stability.Unary
