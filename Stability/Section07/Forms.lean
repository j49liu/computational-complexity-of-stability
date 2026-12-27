import Stability.Section03.LSCoding
import Stability.Section07.Sphere

/-! Homogeneous rational polynomials in four physical coordinates.
The parameter a has degree zero. All monomials in the output template
have the specified physical degree, including before specialization. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Pulses.Word Coordinate Coding

abbrev E := Space 2
abbrev ScalarFamily := ℝ → E → ℝ
abbrev Family := ℝ → E → E

inductive Form : ℕ → ScalarFamily → Prop
  | rat (q : ℚ) : Form 0 (fun _ _ => (q:ℝ))
  | param {d f} : Form d f → Form d (fun a x => a*f a x)
  | add {d f g} : Form d f → Form d g → Form d (fun a x => f a x + g a x)
  | var {d f} (i : Fin 4) : Form d f → Form (d+1) (fun a x => coord x i * f a x)

variable {d m : ℕ} {f g : ScalarFamily}

namespace Form

theorem congr (h : Form d f) (he : ∀ a x, f a x = g a x) : Form d g :=
  (show f = g from funext fun a => funext (he a)) ▸ h

theorem one : Form 0 (fun _ _ => 1) := by simpa using rat 1
theorem zero (d : ℕ) : Form d (fun _ _ => 0) := by
  induction d with
  | zero => simpa using rat 0
  | succ n ih => simpa using var 0 ih

theorem axis (i : Fin 4) : Form 1 (fun _ x => coord x i) := by simpa using var i one

theorem mul (hf : Form d f) (hg : Form m g) :
    Form (d+m) (fun a x => f a x * g a x) := by
  induction hf with
  | rat q =>
    rw [zero_add]
    induction hg with
    | rat r => simpa using rat (q*r)
    | param h ih => exact ih.param.congr fun a x => by ring
    | add h h' ih ih' => exact (ih.add ih').congr fun a x => by ring
    | var i h ih => exact (ih.var i).congr fun a x => by ring
  | param h ih => exact (ih.param).congr fun a x => by ring
  | add h h' ih ih' => exact (ih.add ih').congr fun a x => by ring
  | var i h ih =>
    rw [Nat.succ_add]
    exact (ih.var i).congr fun a x => by ring

theorem neg (h : Form d f) : Form d (fun a x => -f a x) := by
  simpa using (rat (-1)).mul h

theorem sub (h : Form d f) (h' : Form d g) : Form d (fun a x => f a x - g a x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem pow (h : Form d f) (j : ℕ) : Form (d*j) (fun a x => f a x ^ j) := by
  induction j with
  | zero => simpa using one
  | succ j ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem sum {ι : Type} (s : Finset ι) {F : ι → ScalarFamily} (h : ∀ i ∈ s, Form d (F i)) :
    Form d (fun a x => ∑ i ∈ s, F i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero d
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem square : Form 2 (fun _ x => radius x ^ 2) := by
  simp only [radius_sq]
  exact sum (F := fun i _ x => coord x i ^ 2) _ (fun i _ => (axis i).pow 2)

theorem scale (h : Form d f) (a t : ℝ) (x : E) :
    f a (t • x) = t^d * f a x := by
  induction h with
  | rat => simp
  | param _ ih => dsimp only; rw [ih]; ring
  | add _ _ ih jh => dsimp only; rw [ih,jh,mul_add]
  | var i _ ih =>
    dsimp only
    rw [ih,show coord (t • x) i = t * coord x i by simp [coord],pow_succ]
    ring

theorem continuous (h : Form d f) : Continuous (Function.uncurry f) := by
  have hc (i : Fin 4) : Continuous (fun p : ℝ × E => coord p.2 i) :=
    (continuous_apply i).comp ((sep 2).symm.continuous.comp continuous_snd)
  induction h with
  | rat => exact continuous_const
  | param _ ih => exact continuous_fst.mul ih
  | add _ _ ih jh => exact ih.add jh
  | var i _ ih => exact (hc i).mul ih

def pick : Fin 4 → Coordinate := ![z₁,z₂,w₁,w₂]
theorem selected (i : Fin 4) (a : ℝ) (x : E) : atPoint a x (pick i) = coord x i := by
  fin_cases i <;> rfl

theorem bump_degree (i : Fin 4) (p : Term) :
    degree (bump (pick i) p).1 = degree p.1+1 := by
  fin_cases i <;> simp [degree,bump,pick,Fin.sum_univ_two] <;> omega

theorem template (h : Form d f) (v : VectorCode 2) :
    ∃ l : Template.Table 2, (∀ p ∈ l, degree p.1 = d) ∧
      ∀ a x, Template.eval l a x = f a x • Power.read v := by
  induction h with
  | rat q =>
    obtain ⟨c,hc⟩ := rational q
    exact ⟨[(0,0,Template.weighted c v)],by simp [degree],fun a x => by
      simp [Template.eval,monomial,hc]⟩
  | param h ih =>
    obtain ⟨l,hd,he⟩ := ih
    refine ⟨l.map (bump input),?_,fun a x => ?_⟩
    · intro p hp
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      exact hd p hp'
    rw [bump_eval,he,mul_smul]
    rfl
  | add h g ih jh =>
    obtain ⟨l,hd,he⟩ := ih
    obtain ⟨u,hb,hj⟩ := jh
    refine ⟨l++u,?_,fun a x => by rw [Coding.append,he,hj,add_smul]⟩
    exact fun p hp => (List.mem_append.mp hp).elim (hd p) (hb p)
  | var i h ih =>
    obtain ⟨l,hd,he⟩ := ih
    refine ⟨l.map (bump (pick i)),?_,fun a x => ?_⟩
    · intro p hp
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      rw [bump_degree,hd _ hp']
    rw [bump_eval,he,selected,mul_smul]

end Form
end Stability.Radial.Lift
