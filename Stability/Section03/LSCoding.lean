import Stability.Section03.LSArcReturn
import Stability.Section07.Template

/-! Compile the four-variable polynomial family with a natural parameter
to the sparse polynomial input convention. We use the parameter
specialization routine of Section 7. -/
noncomputable section
namespace Stability.Pulses.Word.Coding
open Plane Pad Power Euler Scalar Numeric Coordinate
open Stability.Radial

def atPoint (a : ℝ) (x : Space 2) : Point
  | .input => a
  | .z₁ => x.1 0
  | .z₂ => x.1 1
  | .w₁ => x.2 0
  | .w₂ => x.2 1

theorem rational (q : ℚ) : ∃ c : QCode, val c = (q:ℝ) := by
  obtain ⟨c,hc⟩ : ∃ c : QCode, val c = (q.num:ℝ) := by
    generalize q.num = z
    cases z with
    | ofNat n => exact ⟨natQ n,by simp⟩
    | negSucc n => exact ⟨negQ (natQ (n+1)),by simp⟩
  refine ⟨mulQ c (invQ (natQ q.den)),?_⟩
  rw [mul_val,hc,inv_val,nat_val,← div_eq_mul_inv]
  exact (Rat.cast_def q).symm

abbrev Term := Multi 2 × ℕ × VectorCode 2

def bump (i : Coordinate) (p : Term) : Term :=
  match i with
  | .input => (p.1,p.2.1+1,p.2.2)
  | .z₁ => (((p.1.1.1+1,p.1.1.2),p.1.2),p.2)
  | .z₂ => (((p.1.1.1,p.1.1.2+1),p.1.2),p.2)
  | .w₁ => ((p.1.1,p.1.2 + Pi.single 0 1),p.2)
  | .w₂ => ((p.1.1,p.1.2 + Pi.single 1 1),p.2)

theorem bump_one (i : Coordinate) (p : Term) (a : ℝ) (x : Space 2) :
    monomial x (bump i p).1 * a^(bump i p).2.1 =
      atPoint a x i * (monomial x p.1 * a^p.2.1) := by
  cases i <;> simp [monomial,Fin.prod_univ_two,bump,atPoint,pow_succ] <;> ring

theorem bump_eval (i : Coordinate) (l : Template.Table 2) (a : ℝ) (x : Space 2) :
    Template.eval (l.map (bump i)) a x =
      atPoint a x i • Template.eval l a x := by
  induction l with
  | nil => simp [Template.eval]
  | cons p l ih =>
    have hv : (bump i p).2.2 = p.2.2 := by cases i <;> rfl
    simp only [Template.eval,List.map_cons,List.sum_cons] at *
    rw [ih,bump_one,hv,mul_smul,smul_add]

theorem append (l m : Template.Table 2) (a : ℝ) (x : Space 2) :
    Template.eval (l++m) a x = Template.eval l a x + Template.eval m a x := by
  simp [Template.eval]

theorem scalar (P : Formula) (v : VectorCode 2) :
    ∃ l : Template.Table 2, ∀ (a : ℝ) (x : Space 2),
      Template.eval l a x = value (atPoint a x) P • Power.read v := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨c,hc⟩ := rational q
    exact ⟨[(0,0,Template.weighted c v)],fun a x => by
      simp [Template.eval,hc,monomial]⟩
  | add P Q ih jh =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨l++m,fun a x => by rw [append,hl,hm,map_add,add_smul]⟩
  | mul_X P i ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l.map (bump i),fun a x => by rw [bump_eval,hl,map_mul,value_coord,
      mul_comm,mul_smul]⟩


def vector (a b u v : ℕ) : VectorCode 2 :=
  (Encodable.encode (natQ a,natQ b),![natQ u,natQ v])

theorem evaluate (F : Four) :
    ∃ l : Template.Table 2, ∀ (a : ℝ) (x : Space 2),
      let y := Template.eval l a x
      ((y.1 0,y.1 1),(y.2 0,y.2 1)) = F.read (atPoint a x) := by
  obtain ⟨A,hA⟩ := scalar F.a (vector 1 0 0 0)
  obtain ⟨B,hB⟩ := scalar F.b (vector 0 1 0 0)
  obtain ⟨U,hU⟩ := scalar F.u (vector 0 0 1 0)
  obtain ⟨V,hV⟩ := scalar F.v (vector 0 0 0 1)
  refine ⟨A++B++U++V,fun a x => ?_⟩
  simp [append,hA,hB,hU,hV,vector,Power.read,-Encodable.encode_prod_val,Four.read]

def program (l : Template.Table 2) (e : ℕ) := Poly.encode (Template.specialize l (natQ e))

theorem program_pr (l : Template.Table 2) : Primrec (program l) :=
  (Poly.encode_pr 2).comp ((Template.specialize_pr l).comp natQ_pr)

theorem program_eval (l : Template.Table 2) (e : ℕ) :
    Poly.field 2 (program l e) = Template.eval l e := by
  rw [Poly.field,program,Poly.decode_encode,Template.evaluate,nat_val]

theorem bound_constant (l : Template.Table 2) (e : ℕ) :
    Poly.bound (Poly.decode 2 (program l e)) = Poly.bound (Poly.decode 2 (program l 0)) := by
  simp only [program,Poly.decode_encode,Template.specialize,Poly.bound]
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.foldr_cons]
    rw [ih]

def coords (x : Space 2) : State × State := ((x.1 0,x.1 1),(x.2 0,x.2 1))

theorem coords_injective : Function.Injective coords := by
  intro x y h
  simp only [coords,Prod.mk.injEq] at h
  ext i
  · fin_cases i
    · exact h.1.1
    · exact h.1.2
  · fin_cases i
    · exact h.2.1
    · exact h.2.2

theorem encode (F : Four) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      Poly.bound (Poly.decode 2 (g e)) = Poly.bound (Poly.decode 2 (g 0)) ∧
      ∀ x : Space 2, coords (Poly.field 2 (g e) x) = F.read (atPoint e x) := by
  obtain ⟨l,h⟩ := evaluate F
  exact ⟨program l,program_pr l,fun e => ⟨bound_constant l e,
    fun x => by rw [program_eval]; exact h e x⟩⟩

end Stability.Pulses.Word.Coding
