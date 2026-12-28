import Stability.Section07.IsolatedEven.Cochain

/-!
# Iterated coning subdivision

We evaluate cochains recursively instead of representing a triangulation
explicitly. For a nonempty simplex, cone over its subdivided boundary from
the center. Subdivision commutes with boundary and with maps preserving centers.
-/
namespace Stability.EvenLS
noncomputable section

variable {A : Type}

def seed (c : List A → A) : ℕ → Co A → Co A
  | 0, f, _ => f []
  | k+1, f, l => bd (seed c k (cone (c l) f)) l

def subdiv (c : List A → A) (f : Co A) (l : List A) := seed c l.length f l

def refineCo (c : List A → A) : ℕ → Co A → Co A
  | 0, f => f
  | r+1, f => subdiv c (refineCo c r f)

variable (c : List A → A)

theorem seed_add (k : ℕ) (f g : Co A) :
    seed c k (f+g) = seed c k f + seed c k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    ext l
    simp only [seed,Pi.add_apply,show cone (c l) (f+g) = cone (c l) f + cone (c l) g from rfl,
      ih, bd_add]

theorem refine_add (r : ℕ) (f g : Co A) :
    refineCo c r (f+g) = refineCo c r f + refineCo c r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext l
    simp only [refineCo,ih,subdiv,seed_add,Pi.add_apply]

@[simp] theorem refine_zero (r : ℕ) : refineCo c r 0 = 0 := by
  have h := refine_add c r 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show refineCo c r 0 + refineCo c r 0 =
      refineCo c r 0 + 0 by rw [← h,add_zero]))

theorem seed_bd (k : ℕ) (f : Co A) : seed c (k+1) (bd f) = bd (seed c k f) := by
  induction k generalizing f with
  | zero =>
    ext l
    rw [seed,cone_bd,seed_add]
    have h : seed c 0 (bd (cone (c l) f)) = 0 := rfl
    rw [h,add_zero]
  | succ k ih =>
    ext l
    rw [seed,cone_bd,seed_add,ih,bd_add,bd_bd,add_zero]

theorem subdiv_bd (f : Co A) : subdiv c (bd f) = bd (subdiv c f) := by
  ext l
  cases l with
  | nil => rfl
  | cons x l =>
    unfold subdiv
    rw [List.length_cons,seed_bd]
    apply bd_congr
    intro m _ hm
    rw [Nat.succ.inj hm]

theorem refine_bd (r : ℕ) (f : Co A) :
    refineCo c r (bd f) = bd (refineCo c r f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [refineCo, ih, subdiv_bd, ← refineCo]

theorem refine_nil (r : ℕ) (f : Co A) : refineCo c r f [] = f [] := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

theorem seed_map {a : A → A} (h : ∀ l, c (l.map a) = a (c l)) (k : ℕ) (f : Co A) :
    pull a (seed c k f) = seed c k (pull a f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    ext l
    change bd (seed c k (cone (c (l.map a)) f)) (l.map a) = _
    rw [h]
    change pull a (bd (seed c k (cone (a (c l)) f))) l = _
    rw [pull_bd, ih]
    rfl

theorem refine_map {a : A → A} (h : ∀ l, c (l.map a) = a (c l)) (r : ℕ) (f : Co A) :
    pull a (refineCo c r f) = refineCo c r (pull a f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext l
    change seed c (l.map a).length (refineCo c r f) (l.map a) =
      seed c l.length (refineCo c r (pull a f)) l
    rw [List.length_map]
    change pull a (seed c l.length (refineCo c r f)) l = _
    rw [seed_map c h,ih]

end
end Stability.EvenLS
