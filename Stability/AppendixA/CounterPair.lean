import Stability.AppendixA.CounterBlocks

/-! # Two counters in the factors 2 and 3

An unconditional leap consumes a factor 5. A decrement trades one
factor 2 or 3 for a factor 5. No later test inspects the exponent of 5.
-/

namespace Stability.Counter

abbrev Pair := ℕ × ℕ

def fuel (a b t : ℕ) := 2^a * 3^b * 5^t

def pair (s : Pair) (c : ℕ) := ∃ t, c = fuel s.1 s.2 t

def addA (s : Pair) : Pair := (s.1+1,s.2)
def addB (s : Pair) : Pair := (s.1,s.2+1)
def subA (s : Pair) : Bool × Pair := (decide (0<s.1), s.1-1,s.2)
def subB (s : Pair) : Bool × Pair := (decide (0<s.2), s.1,s.2-1)

variable {p : Source} {i j n : ℕ}

private theorem leap (h : p[i]? = some (j,n)) (hn : n < 4) (a : ℕ) :
    Leads p (i,(n+1)*a) (j,(n+2)*a) := by
  apply Leads.one
  simp only [step,h,act,Nat.mod_eq_of_lt hn,Nat.mul_mod_right,ite_true,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  congr 1
  ring

private theorem jump1 (h : p[i]? = some (j,0)) (a : ℕ) :
    Leads p (i,a) (j,2*a) := by simpa using leap h (by decide) a

private theorem skip (h : p[i]? = some (j,n)) (hn : n < 4) (a : ℕ) (ha : ¬n+1 ∣ a) :
    Leads p (i,a) (i+1,a) := by
  apply Leads.one
  simp [step,h,act,Nat.mod_eq_of_lt hn,mt Nat.dvd_of_mod_eq_zero ha]

private def go (i j : ℕ) : Source := [(i+1,0),(i+2,0),(j,3)]

private theorem comes (h : Fits p i (go i j)) (a : ℕ) :
    Leads p (i,a) (j,5*a) := by
  have h₁ := jump1 (h 0 (i+1,0) rfl) a
  have h₂ := jump1 (h 1 (i+2,0) rfl) (2*a)
  rw [show 2*(2*a) = 4*a by ring] at h₂
  exact h₁.trans (h₂.trans (leap (h 2 (j,3) rfl) (by decide) a))

theorem pair_id : Action pair id := by
  refine ⟨3,by decide,fun i j _ => ⟨go i j,rfl,?_⟩⟩
  rintro p hp ⟨a,b⟩ c ⟨t,rfl⟩
  exact ⟨_,⟨t+1,by dsimp [fuel];ring⟩,comes hp _⟩

theorem pair_incA : Action pair addA := by
  refine ⟨1,by decide,fun i j _ => ⟨[(j,0)],rfl,?_⟩⟩
  rintro p hp ⟨a,b⟩ c ⟨t,rfl⟩
  exact ⟨_,⟨t,by dsimp [fuel,addA];ring⟩,jump1 (hp 0 (j,0) rfl) _⟩

theorem pair_incB : Action pair addB := by
  refine ⟨2,by decide,fun i j _ => ⟨[(i+1,0),(j,1)],rfl,?_⟩⟩
  rintro p hp ⟨a,b⟩ c ⟨t,rfl⟩
  have h := (jump1 (hp 0 (i+1,0) rfl) (fuel a b t)).trans
    (leap (hp 1 (j,1) rfl) (by decide) (fuel a b t))
  exact ⟨_,⟨t,by dsimp [fuel,addB];ring⟩,h⟩

theorem pair_decA : Can pair subA := by
  refine ⟨6,by decide,fun i j k =>
    ⟨[(i+4,1)] ++ go (i+1) k ++ [(i+5,2),(j,3)],rfl,?_⟩⟩
  rintro p hp ⟨a,b⟩ c ⟨t,rfl⟩
  have he := hp 0 (i+4,1) rfl
  cases a with
  | zero =>
    have hn : ¬2 ∣ fuel 0 b t := by
      simp only [fuel,pow_zero,one_mul,Nat.prime_two.dvd_mul]
      exact fun h => h.elim (fun u => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow u))
        (fun u => (by decide : ¬2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow u))
    have h := (skip he (by decide) _ hn).trans (comes hp.left.right _)
    exact ⟨_,⟨t+1,by dsimp [fuel,subA];ring⟩,h⟩
  | succ a =>
    have h := (leap he (by decide) (fuel a b t)).trans
      ((leap (hp 4 (i+5,2) rfl) (by decide) _).trans (leap (hp 5 (j,3) rfl) (by decide) (fuel a b t)))
    change Leads p (i,2*fuel a b t) (j,5*fuel a b t) at h
    rw [show 2*fuel a b t = fuel (a+1) b t by unfold fuel;ring] at h
    exact ⟨_,⟨t+1,by dsimp [fuel,subA];ring⟩,h⟩

theorem pair_decB : Can pair subB := by
  refine ⟨5,by decide,fun i j k =>
    ⟨[(i+4,2)] ++ go (i+1) k ++ [(j,3)],rfl,?_⟩⟩
  rintro p hp ⟨a,b⟩ c ⟨t,rfl⟩
  have he := hp 0 (i+4,2) rfl
  cases b with
  | zero =>
    have hn : ¬3 ∣ fuel a 0 t := by
      simp only [fuel,pow_zero,mul_one,Nat.prime_three.dvd_mul]
      exact fun h => h.elim (fun u => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow u))
        (fun u => (by decide : ¬3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow u))
    have h := (skip he (by decide) _ hn).trans (comes hp.left.right _)
    exact ⟨_,⟨t+1,by dsimp [fuel,subB];ring⟩,h⟩
  | succ b =>
    have h := (leap he (by decide) (fuel a b t)).trans (leap (hp 4 (j,3) rfl) (by decide) (fuel a b t))
    change Leads p (i,3*fuel a b t) (j,5*fuel a b t) at h
    rw [show 3*fuel a b t = fuel a (b+1) t by unfold fuel;ring] at h
    exact ⟨_,⟨t+1,by dsimp [fuel,subB];ring⟩,h⟩

end Stability.Counter
