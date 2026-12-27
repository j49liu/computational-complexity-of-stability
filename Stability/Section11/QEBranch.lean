import Stability.Section11.QEScalar

/-! Finite case distinctions by polynomial signs. Each reachable output
carries a conjunction of sign conditions. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

abbrev Cases (α : Type) := List (Clause × α)

def ret {α : Type} (a : α) : Cases α := [([],a)]

def bind {α β : Type} (c : Cases α) (f : α → Cases β) : Cases β :=
  c.flatMap fun a => (f a.2).map fun b => (a.1 ++ b.1,b.2)

def ask (p : Row) : Cases ℤ := [(-1:ℤ),0,1].map fun i => ([(p,i)],i)

variable {ρ : Env} {α β γ : Type}

def Reaches (ρ : Env) (c : Cases α) (a : α) :=
  ∃ g, (g,a) ∈ c ∧ sat ρ g

def Gives (ρ : Env) (c : Cases α) (P : α → Prop) :=
  (∃ a, Reaches ρ c a) ∧ ∀ a, Reaches ρ c a → P a

variable {c : Cases α} {f : α → Cases β} {a : α} {b : β}
  {P Q : α → Prop} {R : β → Prop}

theorem reaches_ret {x : α} : Reaches ρ (ret a) x ↔ a = x := by
  simp [Reaches,ret,eq_comm]

theorem reaches_bind : Reaches ρ (bind c f) b ↔
    ∃ a, Reaches ρ c a ∧ Reaches ρ (f a) b := by
  constructor
  · rintro ⟨g,hg,hs⟩
    obtain ⟨⟨u,a⟩,ha,h⟩ := List.mem_flatMap.mp hg
    obtain ⟨⟨v,b'⟩,hb,he⟩ := List.mem_map.mp h
    change (u ++ v,b') = (g,b) at he
    cases he
    rw [sat_append] at hs
    exact ⟨a,⟨u,ha,hs.1⟩,v,hb,hs.2⟩
  rintro ⟨a,⟨u,ha,hu⟩,v,hb,hv⟩
  exact ⟨u ++ v,List.mem_flatMap.mpr ⟨(u,a),ha,List.mem_map.mpr ⟨(v,b),hb,rfl⟩⟩,
    (sat_append _ _ _).mpr ⟨hu,hv⟩⟩

theorem Gives.ret (h : P a) : Gives ρ (ret a) P := by
  exact ⟨⟨a,reaches_ret.mpr rfl⟩,fun b hb => reaches_ret.mp hb ▸ h⟩

theorem Gives.mono (h : Gives ρ c P) (k : ∀ a, P a → Q a) : Gives ρ c Q :=
  ⟨h.1,fun a ha => k a (h.2 a ha)⟩

theorem Gives.bind (h : Gives ρ c P) (k : ∀ a, P a → Gives ρ (f a) R) :
    Gives ρ (bind c f) R := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := (k a (h.2 a ha)).1
  refine ⟨⟨b,reaches_bind.mpr ⟨a,ha,hb⟩⟩,?_⟩
  intro b hb
  obtain ⟨x,hx,he⟩ := reaches_bind.mp hb
  exact (k _ (h.2 _ hx)).2 _ he

theorem asks (ρ : Env) (p : Row) : Gives ρ (ask p) (fun i => i = sgn (read ρ p)) := by
  have ht : sgn (read ρ p) ∈ [(-1:ℤ),0,1] := by simpa using signs (read ρ p)
  refine ⟨⟨_,[(p,sgn (read ρ p))],List.mem_map.mpr ⟨_,ht,rfl⟩,by simp⟩,?_⟩
  rintro i ⟨g,hg,hs⟩
  obtain ⟨j,_,h⟩ := List.mem_map.mp hg
  cases h
  simpa [eq_comm] using hs

def run (f : α → Cases α) (n : ℕ) (a : α) : Cases α :=
  (fun s => bind s f)^[n] (ret a)

theorem run_zero (f : α → Cases α) (a) : run f 0 a = ret a := rfl

theorem run_succ (f : α → Cases α) (n) (a) :
    run f (n+1) a = bind (run f n a) f := Function.iterate_succ_apply' _ _ _

theorem run_preserves {f : α → Cases α} {T : ℕ → α → Prop} (n : ℕ)
    (h : T 0 a) (step : ∀ k < n, ∀ x, T k x → Gives ρ (f x) (T (k+1))) :
    Gives ρ (run f n a) (T n) := by
  induction n with
  | zero => exact .ret h
  | succ n ih =>
    rw [run_succ]
    exact (ih fun k hk => step k (by omega)).bind (step n (by omega))

section Printing
variable [Primcodable α] [Primcodable β] [Primcodable γ]

theorem ret_pr : Primrec (ret (α := α)) :=
  Primrec.list_cons.comp ((Primrec.const []).pair .id) (.const [])

theorem ask_pr : Primrec ask :=
  Primrec.list_map (g := fun p : Row => fun i : ℤ => ([(p,i)],i)) (.const _)
    (((Primrec.list_cons.comp .id (.const [])).pair .snd).to₂)

theorem bind_pr {c : γ → Cases α} {f : γ → α → Cases β}
    (hc : Primrec c) (hf : Primrec₂ f) :
    Primrec (fun z => bind (c z) (f z)) := by
  refine Primrec.list_flatMap (g := fun (z : γ) (a : Clause × α) =>
    (f z a.2).map fun b => (a.1 ++ b.1,b.2)) hc ?_
  exact (Primrec.list_map (g := fun z b => (z.2.1 ++ b.1,b.2))
    (hf.comp .fst (Primrec.snd.comp .snd))
    (((Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
      (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂)).to₂

theorem run_pr {f : γ → α → Cases α} {n : γ → ℕ} {a : γ → α}
    (hf : Primrec₂ f) (hn : Primrec n) (ha : Primrec a) :
    Primrec (fun z => run (f z) (n z) (a z)) :=
  Primrec.nat_iterate (h := fun z c => bind c (f z)) hn (ret_pr.comp ha)
    (bind_pr (f := fun z => f z.1) .snd (hf.comp (Primrec.fst.comp .fst) .snd).to₂).to₂

end Printing

end Stability.QE
