import Stability.AppendixB.FiveProgramMass

/-! # Real coefficients and absolute tails for the scalar response -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Finset Complex
open scoped ComplexConjugate

abbrev Pair (n : ℕ) := Fin (n+1) × Fin 3
abbrev Slots := Σ n, Pair n × ℕ

def place (s : Slots) : Multi 3 :=
  let i := s.2.1.1.val
  let j := s.2.1.2.val
  ((i,s.1-i),![s.2.2,j,2-j])

theorem place_inj : Function.Injective place := by
  rintro ⟨m,⟨i,j⟩,a⟩ ⟨n,⟨u,v⟩,b⟩ h
  have hab := congrArg (fun r : Multi 3 => r.2 0) h
  have hjv := congrArg (fun r : Multi 3 => r.2 1) h
  simp only [place,Prod.mk.injEq,Matrix.cons_val_zero,Matrix.cons_val_one] at h hab hjv
  have hm : m = n := by omega
  subst n
  rw [show i = u from Fin.ext (by omega),show j = v from Fin.ext hjv,hab]

def number (r : Multi 3) := r.1.1+r.1.2

def phase (r : Multi 3) := r.1.2 + 3*r.2 2

def raw (k e : ℕ) (r : Multi 3) : ℝ :=
  amplitude k e (number r) * (number r).choose r.1.1 * Nat.choose 2 (r.2 1) *
    (I^(phase r)).re * (I^(r.2 0)).re * (row (number r):ℝ)^(r.2 0) /
      (r.2 0).factorial

def factor (k e : ℕ) (r : Multi 3) :=
  if r.2 1 + r.2 2 = 2 then raw k e r else 0

theorem other (k e : ℕ) {r : Multi 3} (h : r ∉ Set.range place) : factor k e r = 0 := by
  have he : r.2 1 + r.2 2 ≠ 2 := by
    intro ha
    apply h
    refine ⟨⟨number r,(⟨r.1.1,by unfold number; omega⟩,⟨r.2 1,by omega⟩),r.2 0⟩,?_⟩
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · simp [place,number]
    funext i
    fin_cases i <;> simp [place]; omega
  simp [factor,he]

theorem value (k e n : ℕ) (i : Fin (n+1)) (j : Fin 3) (l : ℕ) :
    factor k e (place ⟨n,(i,j),l⟩) = amplitude k e n * n.choose i * Nat.choose 2 j *
      (I^(n-i.val+3*(2-j.val))).re * (I^l).re * (row n:ℝ)^l / l.factorial := by
  have hi : i.val+(n-i.val) = n := by omega
  have hj : j.val+(2-j.val) = 2 := by omega
  simp [factor,raw,number,phase,place,hi,hj]

theorem weight_degree (n : ℕ) (i : Fin (n+1)) (j : Fin 3) (l : ℕ) :
    degree (place ⟨n,(i,j),l⟩) = n+2+l := by
  simp [degree,place,Fin.sum_univ_succ]
  omega

def major (k e R : ℕ) (s : Slots) : ℝ :=
  let n := s.1
  let i := s.2.1.1
  let j := s.2.1.2
  let l := s.2.2
  (amplitude k e n * (n.choose i*(R:ℝ)^n) * (Nat.choose 2 j*(R:ℝ)^2)) *
    (((row n:ℝ)*R)^l / l.factorial)

theorem major_nonneg (k e R : ℕ) (s : Slots) : 0 ≤ major k e R s := by
  have := amp_nonneg k e s.1
  unfold major
  dsimp only
  positivity

theorem phase_le (j : ℕ) : |(I^j).re| ≤ 1 := by
  simpa using abs_re_le_norm (I^j)

theorem dominate (k e R : ℕ) (s : Slots) :
    (R:ℝ)^degree (place s) * |factor k e (place s)| ≤ major k e R s := by
  obtain ⟨n,⟨i,j⟩,l⟩ := s
  rw [weight_degree,value]
  have := amp_nonneg k e n
  simp only [abs_div,abs_mul,abs_of_nonneg this,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),abs_pow]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (phase_le _) (by positivity)) (phase_le _)
      (abs_nonneg _) (by positivity)) (by positivity)) (by positivity)) (by positivity) |>.trans_eq ?_
  simp only [major,pow_add,mul_pow]
  ring

theorem choose_sum (n R : ℕ) : ∑ i : Fin (n+1), n.choose i * (R:ℝ)^n = (2*(R:ℝ))^n := by
  rw [← sum_mul,← Nat.cast_sum,Fin.sum_univ_eq_sum_range,Nat.sum_range_choose,mul_pow]
  simp

theorem mul_sums {α β : Type} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun t : α × β => f t.1 * g t.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    hf.summable.norm hg.summable.norm)

theorem choose_hasSum (n R : ℕ) :
    HasSum (fun i : Fin (n+1) => n.choose i * (R:ℝ)^n) ((2*(R:ℝ))^n) :=
  (choose_sum n R) ▸ hasSum_fintype _

theorem major_row (k e R n : ℕ) :
    HasSum (fun s : Pair n × ℕ => major k e R ⟨n,s⟩) (mass k e R n) := by
  have hf := mul_sums ((choose_hasSum n R).mul_left (amplitude k e n)) (choose_hasSum 2 R)
  have hg := ExpList.series ((row n:ℝ)*R)
  rw [mass]
  apply (mul_sums hf hg).congr_fun
  intro p
  rfl

theorem major_sum (k e R : ℕ) :
    HasSum (major k e R) (∑' n, mass k e R n) := by
  have h := (mass_sum k e R).1
  apply h.hasSum.sigma_of_hasSum (major_row k e R)
  apply (summable_sigma_of_nonneg (major_nonneg k e R)).mpr
  exact ⟨fun n => (major_row k e R n).summable,h.congr fun n => (major_row k e R n).tsum_eq.symm⟩

theorem weighted (k e R : ℕ) :
    Summable (fun r => (R:ℝ)^degree r * |factor k e r|) ∧
      (∑' r, (R:ℝ)^degree r * |factor k e r|) ≤ bound R := by
  let f := fun r => (R:ℝ)^degree r * |factor k e r|
  have hc : Summable (f ∘ place) := Summable.of_nonneg_of_le
    (fun _ => by unfold Function.comp f; positivity) (dominate k e R) (major_sum k e R).summable
  have hs : HasSum f (∑' s, f (place s)) :=
    (place_inj.hasSum_iff (by intro r hr; simp [f,other k e hr])).mp hc.hasSum
  refine ⟨hs.summable,hs.tsum_eq.trans_le ?_⟩
  exact (hc.tsum_le_tsum (dominate k e R) (major_sum k e R).summable).trans
    ((major_sum k e R).tsum_eq.trans_le (mass_sum k e R).2)

end Stability.Five.Program
