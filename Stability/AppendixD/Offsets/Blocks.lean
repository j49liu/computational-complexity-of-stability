import Stability.AppendixD.Offsets.Expansion

/-! Rational blocks and quantitative bounds for each active harmonic. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real Clock Entry Filter

def read (l : List Entry) (e : ℕ) (s : ℝ) := l.map (fun a => a.f e s)

@[simp] theorem read_append (l r : List Entry) (e : ℕ) (s : ℝ) :
    read (l++r) e s = read l e s ++ read r e s := by simp [read]

def half (p d : Entry) :=
  let x := p - constant (1/4) + d
  let y := p - constant (1/4) + -d
  [x,x+constant (1/4),y+constant (1/2),y+constant (1/2)+constant (1/4)]

def first (p d : Entry) := half p d ++ half (p-constant (1/4)) d

def second (p d : Entry) :=
  let x := (p - constant (1/4) + d) * constant (1/2)
  let y := (p - constant (1/4) + -d) * constant (1/2)
  [x,x+constant (1/2),y+constant (1/4),y+constant (1/4)+constant (1/2)]

theorem read_half (p d : Entry) (e : ℕ) (s : ℝ) :
    read (half p d) e s = firstHalf (p.f e s) (d.f e s) := by
  simp [read,half,firstHalf]

@[simp] theorem read_first (p d : Entry) (e : ℕ) (s : ℝ) :
    read (first p d) e s = firstBlock (p.f e s) (d.f e s) := by
  simp [first,firstBlock,read_half]

@[simp] theorem read_second (p d : Entry) (e : ℕ) (s : ℝ) :
    read (second p d) e s = secondBlock (p.f e s) (d.f e s) := by
  simp [read,second,secondBlock,div_eq_mul_inv]

def M (L : ℕ) := 2*L+8

def Accurate (L : ℕ) (k : ℝ) (c : ℕ → ℕ) (F : Signal) (l : List Entry) :=
  ∀ e s, 0 < s → s ≤ 1 →
    s^L * ‖F e s‖ ≤ c e ∧
    ‖harmonics k (read l e s) - (↑(8*π*s^(M L)) : ℂ) * F e s‖ ≤ c e * s^(M L+4)

structure Blocks (L : ℕ) (c : ℕ → ℕ) (F G : Signal) (l : List Entry) : Prop where
  prim : Primrec c
  length : 4 ∣ l.length
  h₁ : Accurate L 1 c F l
  h₂ : Accurate L 2 c G l

variable {L : ℕ} {k : ℝ} {c d : ℕ → ℕ} {F G H J : Signal} {l r : List Entry}

theorem Accurate.append (hf : Accurate L k c F l) (hg : Accurate L k d G r) :
    Accurate L k (fun e => c e + d e) (fun e s => F e s + G e s) (l++r) := by
  intro e s hs hs'
  obtain ⟨ha,hb⟩ := hf e s hs hs'
  obtain ⟨ha',hb'⟩ := hg e s hs hs'
  rw [read_append,harmonics_append,Nat.cast_add,mul_add,add_sub_add_comm]
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
    rw [mul_add]
    exact add_le_add ha ha'
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hb hb')

theorem Blocks.append (h : Blocks L c F G l) (h' : Blocks L d H J r) :
    Blocks L (fun e => c e + d e) (fun e s => F e s + H e s)
      (fun e s => G e s + J e s) (l++r) :=
  ⟨Primrec.nat_add.comp h.prim h'.prim,
    by rw [List.length_append]; exact dvd_add h.length h'.length,
    h.h₁.append h'.h₁,h.h₂.append h'.h₂⟩

theorem Accurate.cancel (L : ℕ) (c : ℕ → ℕ) (k : ℝ) (l : List Entry)
    (h : ∀ e s, harmonics k (read l e s) = 0) : Accurate L k c 0 l := by
  intro e s hs _
  simp only [h,Pi.zero_apply,norm_zero,mul_zero,sub_zero]
  constructor <;> positivity

def budget (a : Entry) (e : ℕ) := a.cap e + 4*(8*a.cap e)^3

theorem budget_pr (a : Entry) : Primrec (budget a) := by
  have hb := Primrec.nat_mul.comp (Primrec.const 8) a.prim
  have hc := Primrec.nat_mul.comp (Primrec.nat_mul.comp hb hb) hb
  exact (Primrec.nat_add.comp a.prim (Primrec.nat_mul.comp (Primrec.const 4) hc)).of_eq
    fun _ => by simp [budget,pow_succ]

theorem perturbation (a : Entry) (hL : a.d ≤ L) (e : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    4 * |sin (2*π*(s^M L*a.f e s)) - 2*π*(s^M L*a.f e s)| ≤
      budget a e * s^(M L+4) := by
  have hu : |2*π*(s^M L*a.f e s)| ≤ (8*a.cap e:ℝ)*s^(L+8) := by
    rw [abs_mul,abs_mul (s^M L),abs_of_pos (by positivity : 0 < 2*π),abs_of_pos (pow_pos hs _),
      show M L = L+(L+8) by unfold M; omega,pow_add,mul_right_comm (s^L),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith [pi_le_four]) (a.scaled_bound hL e hs hs') (by positivity)
        (by norm_num)) (by positivity)
  rw [abs_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_sin_le _) (by norm_num : (0:ℝ) ≤ 4))
  calc
    _ ≤ 4 * ((8*a.cap e:ℝ)*s^(L+8))^3 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hu 3
      linarith [pow_nonneg (abs_nonneg (2*π*(s^M L*a.f e s))) 3]
    _ = 4 * (8*a.cap e:ℝ)^3 * s^((L+8)*3) := by rw [mul_pow,pow_mul,mul_assoc]
    _ ≤ budget a e * s^(M L+4) := by
      apply mul_le_mul _ (pow_le_pow_of_le_one hs.le hs' (by unfold M; omega))
        (by positivity) (by positivity)
      unfold budget
      push_cast
      exact le_add_of_nonneg_left (by positivity)

theorem active (a p : Entry) (hL : a.d ≤ L)
    (h : ∀ e s, harmonics k (read l e s) =
      4*character 1 (p.f e s)*(sin (2*π*(s^M L*a.f e s)):ℂ)) :
    Accurate L k (budget a) (fun e s => (a.f e s:ℂ)*character 1 (p.f e s)) l := by
  intro e s hs hs'
  rw [norm_mul,character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,h]
  constructor
  · exact (a.scaled_bound hL e hs hs').trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have he : (↑(8*π*s^M L) : ℂ) * (↑(a.f e s)*character 1 (p.f e s)) =
      4*character 1 (p.f e s) * ↑(2*π*(s^M L*a.f e s)) := by push_cast; ring
  rw [he,← mul_sub,← Complex.ofReal_sub,norm_mul,norm_mul,character_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  norm_num
  exact perturbation a hL e hs hs'

end Stability.Isolation.Offsets
