import Stability.AppendixA.UnaryInterpreter

/-! # The two inspection states cannot be revisited within a run -/
namespace Stability.Unary
open Logical

variable {m : ℕ} {A B C H : Type}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}

def phase : States A B C → ℕ
  | .inl (.inl (.inl _)) => 0
  | .inl (.inl (.inr _)) => 1
  | .inl (.inr _) => 2
  | .inr (.inl (.inl (.inl _))) => 3
  | .inr (.inl (.inl (.inr _))) => 4
  | .inr (.inl (.inr _)) => 5
  | .inr (.inr _) => 6

theorem phase_step {x y c} (h : (program a b d).edge x c y) :
    phase x ≤ phase y ∧ (x = first ∨ x = second → phase x < phase y) := by
  unfold program at h
  cases h with
  | left h =>
    cases h with
    | left h =>
      cases h with
      | left h => exact ⟨le_rfl,by simp [first,second]⟩
      | right h => exact False.elim h
      | bridge => exact ⟨by change 0 ≤ 1;decide,by simp [first,second]⟩
    | right h => exact ⟨le_rfl,by simp [first,second]⟩
    | bridge => exact ⟨by change 1 ≤ 2;decide,fun _ => by change 1 < 2;decide⟩
  | right h =>
    cases h with
    | left h =>
      cases h with
      | left h =>
        cases h with
        | left h => exact ⟨le_rfl,by simp [first,second]⟩
        | right h => exact False.elim h
        | bridge => exact ⟨by change 3 ≤ 4;decide,by simp [first,second]⟩
      | right h => exact ⟨le_rfl,by simp [first,second]⟩
      | bridge => exact ⟨by change 4 ≤ 5;decide,fun _ => by change 4 < 5;decide⟩
    | right h => exact ⟨le_rfl,by simp [first,second]⟩
    | bridge => exact ⟨by change 5 ≤ 6;decide,by simp [first,second,showPart,Block.seq]⟩
  | bridge => exact ⟨by change 2 ≤ 3;decide,by simp [first,second,showPart,Block.seq]⟩

theorem phase_run {n x s y t} (h : Run (program a b d).edge n x s y t) :
    phase x ≤ phase y := by
  induction h with
  | nil => exact le_rfl
  | cons h _ _ ih => exact (phase_step h).1.trans ih

theorem no_return {p n s t} (hp : p = first ∨ p = second)
    (h : Run (program a b d).edge n p s p t) : n = 0 ∧ s = t := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ h => exact (((phase_step e).2 hp).not_ge (phase_run h)).elim

/-- Uniqueness includes the exact inspection time and the entire store. -/
theorem inspection_once {p q s n r x y} (hp : p = first ∨ p = second)
    (h : Run (program a b d).edge n q s p x)
    (k : Run (program a b d).edge r q s p y) : n = r ∧ x = y := by
  induction h generalizing r with
  | nil =>
    obtain ⟨hr,he⟩ := no_return hp k
    exact ⟨hr.symm,he⟩
  | @cons q c v s t n p x e f h ih =>
    cases k with
    | nil =>
      obtain ⟨_,_⟩ := no_return hp (Run.cons e f h)
      contradiction
    | cons e' f' k' =>
      rcases (program a b d).branch e e' with ⟨rfl,rfl⟩ | hn
      · obtain rfl := f.det f'
        obtain ⟨rfl,rfl⟩ := ih hp k'
        exact ⟨rfl,rfl⟩
      · exact (hn.excludes f f').elim


private theorem length_pos {P : Type} {g : Graph P (Slot (Fin (m+1))) (Option Unit) H}
    {x y s t n} (h : Run g n x s y t) (hne : x ≠ y) : 0 < n := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons => exact Nat.succ_pos _

theorem Visits.ordered {x y j T r : ℕ} (h : Visits a b d x y j T r) :
    ∃ i l, 0 < i ∧ i < l ∧ l < r ∧
      (∀ k w, Run (program a b d).edge k (program a b d).start (start m H x) first w ↔
        k = i ∧ w = visible m H x j) ∧
      (∀ k w, Run (program a b d).edge k (program a b d).start (start m H x) second w ↔
        k = l ∧ w = visible m H x (j+T)) := by
  obtain ⟨i,l,t,rfl,h₁,h₂,h₃⟩ := h
  have hi := length_pos h₁ (fun e => by
    have h₀ : (0:ℕ) = 1 := congrArg phase e
    contradiction)
  have hl := length_pos h₂ (fun e => by
    have h₀ : (1:ℕ) = 4 := congrArg phase e
    contradiction)
  have ht := length_pos h₃ (fun e => by
    have h₀ : (4:ℕ) = 6 := congrArg phase e
    contradiction)
  refine ⟨i,l+i,hi,by omega,by omega,?_,?_⟩
  · intro k w
    refine ⟨fun hw => inspection_once (.inl rfl) hw h₁,?_⟩
    rintro ⟨rfl,rfl⟩
    exact h₁
  intro k w
  refine ⟨fun hw => inspection_once (.inr rfl) hw (h₁.append h₂),?_⟩
  rintro ⟨rfl,rfl⟩
  exact h₁.append h₂


open Counter.Print in
theorem Interpreter.account {K : ℕ} {c : Padding.Cost} (h : Interpreter a b d K c)
    {x y : Boundary} {t : ℕ} (hr : Epoch (program a b d) x y t) :
    x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ 0 < t ∧ t ≤ K*(Padding.clock c x.1 x.2.1+1) ∧
      (∃ z, Visits a b d (enter x) z x.1 (Padding.clock c x.1 x.2.1) t) ∧
      ∀ i q w, Run (program a b d).edge i (program a b d).start (start m H (enter x)) q w →
        cells w ≤ K*(Padding.clock c x.1 x.2.1+1) := by
  obtain ⟨z,he,_⟩ := hr
  obtain ⟨j,n,u,v,hx,hy,hv,ht,hw⟩ := h.complete _ _ _ he
  have e : ((x.1,x.2.1,sample x.2.2) : Job) = (j,n,u) := write_inj hx
  have e' : ((y.1,y.2.1,z) : Job) = (j,n,v) := write_inj (start_inj m H hy)
  obtain ⟨hi,hk,_⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
  obtain ⟨hi',hk',_⟩ := (Prod.mk.inj e').imp_right Prod.mk.inj
  obtain ⟨i,l,hi₁,hi₂,hi₃,_⟩ := hv.ordered
  exact ⟨hi.trans hi'.symm,hk.trans hk'.symm,by omega,hi.symm ▸ hk.symm ▸ ht,
    ⟨_,hi.symm ▸ hk.symm ▸ hv⟩,hi.symm ▸ hk.symm ▸ hw⟩


theorem visible_inj (m : ℕ) (H : Type) (x : ℕ) : Function.Injective (visible m H x) := by
  intro i j h
  have he := congrArg (fun s : Memory m H => (s.1 (.bank true 0)).length) h
  simpa [visible_value,word,unary] using he

/-- Even when the output record and duration are not specified, the
input determines both displayed lengths. -/
theorem Visits.unique {x y y' j j' T T' t t' : ℕ} (h : Visits a b d x y j T t)
    (h' : Visits a b d x y' j' T' t') : j = j' ∧ T = T' := by
  obtain ⟨_,_,_,_,ha,hb,_⟩ := h
  obtain ⟨_,_,_,_,ha',hb',_⟩ := h'
  have hj := visible_inj m H x (inspection_once (.inl rfl) ha ha').2
  have hl := visible_inj m H x (inspection_once (.inr rfl) (ha.append hb) (ha'.append hb')).2
  exact ⟨hj,by omega⟩

end Stability.Unary
