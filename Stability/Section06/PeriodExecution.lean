import Stability.Section05.PeriodReference
import Stability.Section06.StackPeriods

/-! # Graph paths realized by differential equations

Each generator is specified by solutions of the period equations. The
dilation uses the real circle at the given radii. The oval solutions
are required on both branches up to their common endpoint limits. -/
noncomputable section
namespace Stability.Period

namespace Law

def reverse (T : ℝ → Law) (s : ℝ) : Law :=
  let L := T (1-s)
  ⟨-L.a,-L.b,-L.c,-L.p,-L.q⟩

theorem reverse_reverse (T : ℝ → Law) : reverse (reverse T) = T := by
  funext s
  simp [reverse]

theorem Carries.reverse {T : ℝ → Law} {p q : ℝ × ℝ} (h : Carries T p q) :
    Carries (Law.reverse T) q p := by
  obtain ⟨x,y,hx,hy,hd⟩ := h
  refine ⟨fun t => x (1-t),fun t => y (1-t),by simpa,by simpa,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := hd (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hh := (hasDerivAt_id' t).const_sub 1
  constructor
  · convert! ha.comp t hh using 1
    simp only [Law.reverse,row₁,lin₁]
    ring
  convert! hb.comp t hh using 1
  simp only [Law.reverse,row₂,lin₂]
  ring

theorem reverse_iff {T : ℝ → Law} {p q : ℝ × ℝ} :
    Carries (reverse T) p q ↔ Carries T q p :=
  ⟨fun h => by simpa [reverse_reverse] using h.reverse,fun h => h.reverse⟩

end Law

namespace Branch

def oval (s P : ℝ) (x y : ℝ × ℝ) := Oval.Twice s (x.1-P) (y.1-P) ∧ x.2 = y.2

def Motion (r q : ℝ) : Loop → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  | .base => Law.Carries (law r q)
  | .back => Law.Carries (Law.reverse (law r q))
  | .first => oval 1 (P₁ 1 r 0)
  | .second => oval (Real.sqrt 2) (P₁ 4 q 0)
  | .unfirst => fun x y => oval 1 (P₁ 1 r 0) y x
  | .unsecond => fun x y => oval (Real.sqrt 2) (P₁ 4 q 0) y x

def Moves (r q : ℝ) : List Loop → (ℝ × ℝ) → (ℝ × ℝ) → Prop
  | [], x, y => x = y
  | l :: w, x, y => ∃ z, Motion r q l x z ∧ Moves r q w z y

theorem oval_iff {s P : ℝ} {x y : ℝ × ℝ} :
    oval s P x y ↔ y = (x.1+s*Oval.period,x.2) := by
  rw [oval,Oval.twice_iff,Prod.ext_iff]
  simp only
  constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨by linarith,h'.symm⟩

theorem back_iff (a : Actions) (x y : ℝ × ℝ) :
    x = a.step y .base ↔ y = a.step x .back := by
  have hp : 0 < rho := zero_lt_one.trans one_lt_rho
  obtain ⟨l,m,hx⟩ : ∃ l m, a.code l m = x := ⟨_,_,a.code_decode x⟩
  obtain ⟨p,q,hy⟩ : ∃ p q, a.code p q = y := ⟨_,_,a.code_decode y⟩
  subst x y
  constructor
  · intro h
    rw [h,a.base_code,a.back_code,inv_mul_cancel_left₀ hp.ne',mul_inv_cancel_left₀ hp.ne']
  intro h
  rw [h,a.back_code,a.base_code,inv_mul_cancel_left₀ hp.ne',mul_inv_cancel_left₀ hp.ne']

theorem word_transport {r q : ℝ} (hr : Small 1 r) (hq : Small 4 q) :
    ∃ a : Actions, a.P = center r q ∧ a.p = Oval.period ∧
    ∀ w x y, Moves r q w x y ↔ a.run w x = y := by
  obtain ⟨a,hP,hp,hb,_⟩ := exact_generators hr hq
  have hh (l : Loop) (x y : ℝ × ℝ) : Motion r q l x y ↔ y = a.step x l := by
    cases l with
    | base => exact hb _ _
    | back => rw [Motion,Law.reverse_iff,hb,back_iff]
    | first => simp [Motion,oval_iff,Actions.step,hp]
    | second => simp [Motion,oval_iff,Actions.step,hp]
    | unfirst =>
      simp only [Motion,oval_iff,Actions.step,hp,one_mul,Prod.ext_iff]
      constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨by linarith,h'.symm⟩
    | unsecond =>
      simp only [Motion,oval_iff,Actions.step,hp,Prod.ext_iff]
      constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨by linarith,h'.symm⟩
  refine ⟨a,hP,hp,?_⟩
  intro w
  induction w with
  | nil => exact fun _ _ => Iff.rfl
  | cons l w ih =>
    intro x y
    simp only [Moves,hh,ih,exists_eq_left,Actions.run,List.foldl_cons]

theorem reference : Small 1 (1/4) ∧ Small 4 (1/4) ∧
    (1/4:ℝ)^2 ≠ 2*(1/4)^2 := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> norm_num

end Branch
end Stability.Period

namespace Stability.Stack
open Period Branch

theorem period_paths (b : ℕ) {η : ℝ} (hη : 0 < η) (hs : η < 1/2) :
    ∃ (a : Actions) (m : ℕ), a.P = center (1/4) (1/4) ∧ a.p = Oval.period ∧ 1000 < rho ^ m ∧
    ∀ {I : Type} (edge : I → Move b → I → Prop) (d : ℝ), η/10 ≤ d → d ≤ η →
      ((∃ w : I → Bool → Word b, ∀ i v j, edge i v j → Matches v (w i) (w j)) ↔
        ∃ X : I → ℝ × ℝ, (∀ i k, |readback a (X i) k| < d) ∧
          ∀ i v j, edge i v j → Moves (1/4) (1/4) (loops m v) (X i) (X j)) := by
  obtain ⟨a,hP,hp,ha⟩ := word_transport reference.1 reference.2.1
  obtain ⟨m,hm,he⟩ := paths a b hη hs
  refine ⟨a,m,hP,hp,hm,?_⟩
  intro I edge d hd hd'
  simpa only [ha] using he edge d hd hd'

end Stability.Stack
