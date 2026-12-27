import Stability.AppendixA.CounterOrderedCompiler

/-! # Moving a three-cell window on an unbounded binary tape

The external operations only sample and rewrite three bits. The new
position comes from the displacement supplied by the verified record.
The control state, port name and displacement are unrestricted on input. -/
namespace Stability.Unary
open Counter.Print Counter.Print.Ordered PortWalk PortWalk.Tape

abbrev External := ℕ × (ℤ → Bool) × ℤ × ℕ

def sample (x : External) : Data := ((x.1,fun k => x.2.1 (-delta k)),x.2.2)

def patch (x : External) (z : Data) : External :=
  (z.1.1,(fun i =>
    let t := i + z.2.1
    if -1 ≤ t ∧ t ≤ 1 then z.1.2 (slot t) else x.2.1 t),z.2)

theorem slot_read {t : ℤ} (h : -1 ≤ t ∧ t ≤ 1) : -delta (slot t) = t := by
  obtain ⟨hl,hu⟩ := h
  interval_cases t <;> decide

variable {N : ℕ} (M : Machine (Fin N))

def external (x : Cfg N × ℕ) : External :=
  (x.1.1.val,x.1.2,(code (entry M (view x.1) x.2)).2)

theorem sample_external (x : Cfg N) (i : ℕ) :
    sample (external M (x,i)) = code (entry M (view x) i) := rfl

theorem unchanged {x y : Cfg N} {i k : ℕ} (h : (ports M).step (x,i) = some (y,k))
    (r : ℤ) (hr : ¬(-1 ≤ r + (output M y k).2.1 ∧ r + (output M y k).2.1 ≤ 1)) :
    y.2 r = x.2 (r + (output M y k).2.1) := by
  rcases (valid_step M h).eq_or_lt with rfl | hi
  · cases e : M.run x with
    | none => simp [Ports.step,ports,e] at h
    | some u =>
      change (ports M).step (x,(ports M).degree x) = _ at h
      rw [(ports M).step_up x u e] at h
      obtain ⟨eu,ek⟩ := Prod.mk.inj (Option.some.inj h)
      subst u; subst k
      have ed : (output M y ((ports M).index x + 1)).2.1 = delta (M.move (key x)) := by
        change (output M y (Ordered.index M x + 1)).2.1 = _
        rw [← advance_output M e,advance,Machine.scanned_view]
      rw [ed] at hr ⊢
      rw [← ((M.run_iff _ _).mp e).2,Machine.applyRule]
      exact ite_eq_right (by omega)
  rw [(ports M).step_down x i hi] at h
  obtain ⟨eu,ek⟩ := Prod.mk.inj (Option.some.inj h)
  subst k
  let q := (incoming M (view x))[i]
  have hm := (mem_incoming M (view x) _).mp (List.getElem_mem hi)
  have ey : y = M.undo q x := by rw [← eu]; exact dite_eq_left hi
  have ed : (output M y 0).2.1 = -delta (M.move q) := by
    rw [ey,← retreat_output M hm]
    rfl
  rw [ed] at hr ⊢
  have := delta_bounds (M.move q)
  rw [ey,Machine.undo,← sub_eq_add_neg]
  exact ite_eq_right (by omega)

theorem patch_step {x y : Cfg N} {i k : ℕ} (h : (ports M).step (x,i) = some (y,k)) :
    patch (external M (x,i)) (code (output M y k)) = external M (y,k) := by
  refine Prod.ext rfl (Prod.ext (funext fun r => ?_) rfl)
  let z := (output M y k).2.1
  change (if -1 ≤ r+z ∧ r+z ≤ 1 then y.2 (-delta (slot (r+z)) - z)
    else x.2 (r+z)) = y.2 r
  split
  next he => rw [slot_read he,add_sub_cancel_right]
  next he => exact (unchanged M h r he).symm

theorem external_inj {x y : Cfg N} {i k : ℕ}
    (hi : i ≤ (incoming M (view x)).length) (hk : k ≤ (incoming M (view y)).length)
    (he : external M (x,i) = external M (y,k)) : (x,i) = (y,k) := by
  have hx : x = y := Prod.ext (Fin.ext (congrArg Prod.fst he))
    (congrArg (fun z => z.2.1) he)
  subst y
  have hh := code_inj (show code (entry M (view x) i) = code (entry M (view x) k)
    from congrArg sample he)
  have hr := congrArg (parse M) hh
  rw [(parse_iff _ _ _).mpr ⟨hi,rfl⟩,(parse_iff _ _ _).mpr ⟨hk,rfl⟩] at hr
  rw [Option.some.inj hr]

theorem local_step {x : External} {z : Data}
    (h : forward (matrix M) (sample x) = some z) :
    ∃ u i v k, x = external M (u,i) ∧ (ports M).step (u,i) = some (v,k) ∧
      patch x z = external M (v,k) := by
  obtain ⟨w,i,hi,he⟩ := forward_valid M h
  let u : Cfg N := (w.1,x.2.1)
  have hw : view u = w := Prod.ext rfl (congrArg (fun y => y.1.2) he)
  have hx : x = external M (u,i) := by
    unfold external
    dsimp only
    rw [hw]
    exact Prod.ext (congrArg (fun y => y.1.1) he) (Prod.ext rfl (congrArg (fun r : Data => r.2) he))
  rw [he,forward_entry _ _ _ hi,← hw] at h
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨v,k,hv,rfl⟩ := (depart_iff _ _ _ _).mp hr
  exact ⟨u,i,v,k,hx,hv,by rw [hx];exact patch_step M hv⟩

end Stability.Unary
