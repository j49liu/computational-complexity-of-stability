import Stability.Section06.PeriodSegmentVisits
import Stability.Section06.PeriodSegmentWirePorts

/-! # Return times on a lifted wire trace

A success edge returns to the entry section. The positivity of each
passage duration puts these visits in strict order, and the absence of
ordinary edges entering the start forces the last return at the endpoint. -/

noncomputable section
namespace Stability.Period.Routing.Chart.Segment.Network.Trace
open Set Stack Routing.Cross

variable {I A : Type} {b : ℕ} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {N : Set U} {G : U → U} {R η D B : ℝ} {h : Width b R η}
  {n : Network N G R η (wireGraph p f)} {γ : ℝ → U} {q k : p.Q}
  {u v : Bool → Word b} {l : List (WireEdge p)} {hit : U → Prop}

private theorem entry (t : n.Trace h B γ D q u l k v) : γ 0 = (n.site q).place h u := by
  cases t with
  | nil he => exact he
  | cons _ _ _ he => exact he

private theorem empty (t : n.Trace h B γ D q u [] k v) : D = 0 ∧ q = k := by
  cases t
  exact ⟨rfl,rfl⟩

private theorem positive_returns (t : n.Trace h B γ D q u l k v)
    (hh : ∀ w, hit ((n.site p.start).place h w)) :
    ∃ a : Fin (l.countP WireEdge.success) → ℝ, StrictMono a ∧
      (∀ i, a i ∈ Ioc 0 D ∧ hit (γ (a i))) ∧
      (k = p.start → l ≠ [] → ∃ i, a i = D) := by
  induction t with
  | nil =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ h => (h rfl).elim⟩
  | @cons γ δ d D j u v w l k hm hd _ _ he _ hs tr ih =>
    obtain ⟨a,ha,hx,hl⟩ := ih
    let z := fun i => d + a i
    have hz : StrictMono z := fun _ _ e => add_lt_add_right (ha e) d
    have hb (i) : z i ∈ Ioc 0 (d+D) ∧ hit (γ (z i)) := by
      obtain ⟨⟨hi,hi'⟩,hh'⟩ := hx i
      refine ⟨⟨add_pos hd hi,add_le_add_right hi' d⟩,?_⟩
      rw [show z i = d+a i from rfl,hs _ hi.le]
      exact hh'
    by_cases hj : j.success = true
    · rw [List.countP_cons_of_pos hj]
      have hm : StrictMono (Fin.cons d z) :=
        Fin.strictMono_cons.mpr ⟨fun i => lt_add_of_pos_right _ (hx i).1.1,hz⟩
      refine ⟨_,hm,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          have hj' : (wireGraph p f).dst j = p.start := by rw [WireEdge.success_iff.mp hj]; rfl
          rw [Fin.cons_zero,he,hj']
          exact ⟨⟨hd,le_add_of_nonneg_right tr.nonneg⟩,hh v⟩
        | succ i => rw [Fin.cons_succ]; exact hb i
      intro hk _
      by_cases e : l = []
      · subst l
        exact ⟨0,by rw [Fin.cons_zero,tr.empty.1,add_zero]⟩
      obtain ⟨i,hi⟩ := hl hk e
      exact ⟨i.succ,by rw [Fin.cons_succ]; exact congrArg (d+·) hi⟩
    rw [List.countP_cons_of_neg hj]
    refine ⟨z,hz,hb,fun hk _ => ?_⟩
    have e : l ≠ [] := by
      intro e
      subst l
      have hj' : j.dst = p.start := tr.empty.2.trans hk
      have h := WireEdge.ordinary (Bool.eq_false_iff.mpr hj)
      rw [hj'] at h
      exact p.first h
    obtain ⟨i,hi⟩ := hl hk e
    exact ⟨i,congrArg (d+·) hi⟩

theorem returns (t : n.Trace h B γ D p.start u l p.start v)
    (hh : ∀ w, hit ((n.site p.start).place h w)) :
    ∃ times : Fin (l.countP WireEdge.success+1) → ℝ, StrictMono times ∧
      (∀ i, times i ∈ Icc 0 D ∧ hit (γ (times i))) ∧
      times 0 = 0 ∧ times (Fin.last _) = D := by
  obtain ⟨a,ha,hx,hl⟩ := t.positive_returns hh
  have hm : StrictMono (Fin.cons (0:ℝ) a) :=
    Fin.strictMono_cons.mpr ⟨fun i => (hx i).1.1,ha⟩
  have hv (i) : Fin.cons (α := fun _ => ℝ) 0 a i ∈ Icc 0 D ∧
      hit (γ (Fin.cons (α := fun _ => ℝ) 0 a i)) := by
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,t.entry]; exact ⟨⟨le_rfl,t.nonneg⟩,hh u⟩
    | succ i => rw [Fin.cons_succ]; exact ⟨Ioc_subset_Icc_self (hx i).1,(hx i).2⟩
  refine ⟨_,hm,hv,Fin.cons_zero ..,le_antisymm (hv _).1.2 ?_⟩
  by_cases e : l = []
  · subst l
    rw [t.empty.1]
    exact (hv _).1.1
  obtain ⟨i,hi⟩ := hl rfl e
  have he := hm.monotone (Fin.le_last i.succ)
  rwa [Fin.cons_succ,hi] at he

end Stability.Period.Routing.Chart.Segment.Network.Trace
