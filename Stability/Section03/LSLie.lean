import Stability.Section03.LSSigns

/-!
The Lie algebra part of Lemma 3.3. The relation Gen records a finite
expression built from the permitted radial and angular generators by
addition, Laurent scaling, shear pullbacks and Lie brackets. Parameters
are outside the relation, so a derivation describes one fixed template.
This file concerns tangent vectors, before approximating them by flows.
-/
noncomputable section
namespace Stability.Pulses.Lie
open Real

abbrev Time := {T : ℝ // 0 < T}
abbrev Coeff := ℕ → Time → ℝ → ℝ
abbrev Component := ℕ → Time → ℝ → ℝ → ℝ

def c := 2 * π
def slope (t : Time) := c * (t:ℝ)^3
def shift (t : Time) (φ : ℝ) := c / (t:ℝ)^2 * sin φ
def phase (t : Time) (x φ : ℝ) := φ + slope t * x

/-- Multipliers for the small generators. The constants are rational,
the parameter is the input index, and positive and negative integral
powers use only the clock parameter. -/
inductive Laurent : (ℕ → Time → ℝ) → Prop
| rat (q : ℚ) : Laurent (fun _ _ => (q:ℝ))
| param : Laurent (fun e _ => e)
| pow (n : ℕ) : Laurent (fun _ t => (t:ℝ)^n)
| inv (n : ℕ) : Laurent (fun _ t => ((t:ℝ)^n)⁻¹)

/-- The final three rules are the radial bracket, the bracket with
c times the angular derivative on the left, and the bracket with c
times the radial derivative on the left. These special cases suffice. -/
inductive Gen : Component → Component → Prop
| one : Gen (fun _ _ _ _ => c) 0
| linear : Gen (fun _ _ x _ => c*x) 0
| quad : Gen (fun _ _ x _ => c*x^2) 0
| angle : Gen 0 (fun _ _ _ _ => c)
| radSin : Gen (fun _ _ _ φ => c*sin φ) 0
| radCos : Gen (fun _ _ _ φ => c*cos φ) 0
| angSin : Gen 0 (fun _ _ _ φ => c*sin φ)
| angCos : Gen 0 (fun _ _ _ φ => c*cos φ)
| add {f g u v} : Gen f g → Gen u v → Gen (f+u) (g+v)
| scale {a f g} : Laurent a → Gen f g →
    Gen (fun e t x φ => a e t * f e t x φ) (fun e t x φ => a e t * g e t x φ)
| rotate {f} (n : ℕ) : Gen f 0 →
    Gen (fun e t x φ => f e t x (φ + c * (t:ℝ)^n)) 0
| backward {f} (n : ℕ) : Gen f 0 →
    Gen (fun e t x φ => f e t x (φ - c * (t:ℝ)^n)) 0
| translate {f} : Gen f 0 →
    Gen (fun e t x φ => f e t (x + shift t φ) φ) 0
| shear {f g} : Gen f g →
    Gen (fun e t x φ => f e t x (phase t x φ))
      (fun e t x φ => g e t x (phase t x φ) - slope t * f e t x (phase t x φ))
| radBracket {f g} : Gen f 0 → Gen g 0 →
    Gen (fun e t x φ => f e t x φ * deriv (fun z => g e t z φ) x -
      g e t x φ * deriv (fun z => f e t z φ) x) 0
| angDiff {f} : Gen f 0 →
    Gen (fun e t x φ => c * deriv (fun z => f e t x z) φ) 0
| radDiff {g} : Gen 0 g →
    Gen 0 (fun e t x φ => c * deriv (fun z => g e t z φ) x)

theorem Gen.congr {f g u v : Component} (h : Gen f g)
    (hf : ∀ e t x φ, f e t x φ = u e t x φ)
    (hg : ∀ e t x φ, g e t x φ = v e t x φ) : Gen u v := by
  have h₁ : f = u := by funext e t x φ; exact hf _ _ _ _
  have h₂ : g = v := by funext e t x φ; exact hg _ _ _ _
  exact h₁ ▸ h₂ ▸ h

theorem Gen.scaleR {a f} (h : Gen f 0) (ha : Laurent a) :
    Gen (fun e t x φ => a e t * f e t x φ) 0 := by
  exact (Gen.scale ha h).congr (fun _ _ _ _ => rfl) (by intros; simp)

theorem Gen.scaleA {a g} (h : Gen 0 g) (ha : Laurent a) :
    Gen 0 (fun e t x φ => a e t * g e t x φ) := by
  exact (Gen.scale ha h).congr (by intros; simp) (fun _ _ _ _ => rfl)

theorem Gen.shearA {g} (h : Gen 0 g) :
    Gen 0 (fun e t x φ => g e t x (phase t x φ)) := by
  exact h.shear.congr (fun _ _ _ _ => rfl) (by intros; simp)

theorem Gen.translated {f} (h : Gen f 0) (n : ℕ) :
    Gen (fun e t x φ => f e t (x + shift t (φ + c * (t:ℝ)^n)) φ) 0 := by
  exact ((h.backward n).translate.rotate n).congr (by intros; simp) (fun _ _ _ _ => rfl)

private theorem phaseDeriv (t : Time) (x φ : ℝ) :
    HasDerivAt (fun z => phase t z φ) (slope t) x := by
  simpa [phase] using (((hasDerivAt_id' x).const_mul (slope t)).const_add φ)

theorem cosine_shear : Gen (fun _ t x φ => c^2 * cos (phase t x φ)) 0 := by
  refine (Gen.radSin.angDiff.shear.add Gen.angSin.shearA.radDiff).congr ?_ ?_
  · intro e t x φ
    simp only [Pi.add_apply,Pi.zero_apply,deriv_const_mul_field,Real.deriv_sin]
    ring
  · intro e t x φ
    simp only [Pi.add_apply,Pi.zero_apply,deriv_const_mul_field,Real.deriv_sin,
      (phaseDeriv t x φ).sin.deriv]
    ring

theorem sine_shear : Gen (fun _ t x φ => c^2 * sin (phase t x φ)) 0 := by
  have hr := (Gen.radCos.scaleR (Laurent.rat (-1))).angDiff.shear
  have ha := (Gen.angCos.scaleA (Laurent.rat (-1))).shearA.radDiff
  refine (hr.add ha).congr ?_ ?_
  · intro e t x φ
    simp only [Pi.add_apply,Pi.zero_apply,deriv_const_mul_field,Real.deriv_cos,
      Rat.cast_neg,Rat.cast_one]
    ring
  · intro e t x φ
    simp only [Pi.add_apply,Pi.zero_apply,deriv_const_mul_field,Real.deriv_cos,
      Rat.cast_neg,Rat.cast_one,(phaseDeriv t x φ).cos.deriv]
    ring


def probe (n : ℕ) (t : Time) (φ : ℝ) := c * (t:ℝ) * sin (φ + c * (t:ℝ)^n)

theorem cosine_probe (n : ℕ) :
    Gen (fun _ t _ φ => c^5 * cos (c * probe n t φ)) 0 := by
  have hr := (cosine_shear.radBracket (sine_shear.translated n)).scaleR (Laurent.inv 3)
  refine hr.congr ?_ (fun _ _ _ _ => rfl)
  intro e t x φ
  let b := shift t (φ + c * (t:ℝ)^n)
  have hd : HasDerivAt (fun z => phase t (z+b) φ) (slope t) x := by
    simpa [Function.comp_def] using (phaseDeriv t (x+b) φ).comp x ((hasDerivAt_id' x).add_const b)
  have hphase : phase t (x+b) φ - phase t x φ = c * probe n t φ := by
    have ht := t.property
    unfold b phase shift slope probe
    field_simp
    ring
  change ((t:ℝ)^3)⁻¹ * (c^2 * cos (phase t x φ) * deriv
    (fun z => c^2 * sin (phase t (z+b) φ)) x - c^2 * sin (phase t (x+b) φ) *
      deriv (fun z => c^2 * cos (phase t z φ)) x) = _
  rw [deriv_const_mul_field, hd.sin.deriv, deriv_const_mul_field,
    (phaseDeriv t x φ).cos.deriv, ← hphase, Real.cos_sub]
  have ht := t.property
  unfold slope
  field_simp
  ring

/-- A generated radial coefficient up to a common positive power of c. -/
def AtPower (f : Coeff) (k : ℕ) := Gen (fun e t _ φ => c^k * f e t φ) 0

theorem AtPower.raise {f k} (h : AtPower f k) : AtPower f (k+1) := by
  unfold AtPower at *
  refine (h.radBracket Gen.linear).congr ?_ (fun _ _ _ _ => rfl)
  intro e t x φ
  rw [deriv_const_mul_id,deriv_const,pow_succ]; ring

theorem AtPower.lift {f k u} (h : AtPower f k) (hk : k ≤ u) : AtPower f u := by
  induction u, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.raise

def Express (f : Coeff) := ∃ k, 0 < k ∧ AtPower f k

theorem Express.add {f g} (hf : Express f) (hg : Express g) : Express (f+g) := by
  obtain ⟨k,hk,hfr⟩ := hf
  obtain ⟨m,_,hgr⟩ := hg
  have hl := hfr.lift (le_max_left k m)
  have hr := hgr.lift (le_max_right k m)
  unfold AtPower at *
  exact ⟨max k m,hk.trans_le (le_max_left _ _),(hl.add hr).congr
    (by intros; simp [mul_add]) (by intros; simp)⟩

theorem Express.scale {f a} (h : Express f) (ha : Laurent a) :
    Express (fun e t φ => a e t * f e t φ) := by
  obtain ⟨k,hk,hfr⟩ := h
  unfold AtPower at *
  exact ⟨k,hk,(hfr.scaleR ha).congr (by intros; ring) (fun _ _ _ _ => rfl)⟩

theorem Express.neg {f} (h : Express f) : Express (-f) := by
  have he : (fun e t φ => ((-1:ℚ):ℝ) * f e t φ) = -f := by funext e t φ; simp
  rw [← he]
  exact h.scale (Laurent.rat (-1))

theorem Express.sub {f g} (hf : Express f) (hg : Express g) : Express (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem AtPower.linear {f k} (h : AtPower f k) :
    Gen (fun e t x φ => c^(k+1) * (x * f e t φ)) 0 := by
  unfold AtPower at h
  refine ((h.radBracket Gen.quad).scaleR (Laurent.rat (1/2))).congr ?_ (fun _ _ _ _ => rfl)
  intro e t x φ
  have hd : deriv (fun z : ℝ => c*z^2) x = c * (2*x) := by
    simp
  rw [hd,deriv_const,pow_succ]
  push_cast
  ring

theorem Express.mul {f g} (hf : Express f) (hg : Express g) : Express (f*g) := by
  obtain ⟨k,hk,hfr⟩ := hf
  obtain ⟨m,_,hgr⟩ := hg
  have hl := hgr.linear
  unfold AtPower at *
  refine ⟨k+(m+1),by omega,(hfr.radBracket hl).congr ?_ (fun _ _ _ _ => rfl)⟩
  intro e t x φ
  simp only [deriv_const,deriv_const_mul_field,deriv_mul_const_field,
    deriv_id'', Pi.mul_apply]
  rw [pow_add]
  ring

theorem Express.constant {a} (ha : Laurent a) : Express (fun e t _ => a e t) := by
  refine ⟨1,by decide,(Gen.one.scaleR ha).congr ?_ (fun _ _ _ _ => rfl)⟩
  intros; ring

theorem Express.nat (n : ℕ) : Express (fun _ _ _ => (n:ℝ)) := by
  simpa using Express.constant (Laurent.rat n)

theorem Express.pow {f} (hf : Express f) (n : ℕ) : Express (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have he : (1:Coeff) = (fun _ _ _ => ((1:ℕ):ℝ)) := by funext e t φ; simp
    rw [he]
    exact Express.nat _
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf

theorem express_probe (n : ℕ) : Express (fun _ t φ => probe n t φ) := by
  refine ⟨1,by decide,?_⟩
  have hr := (Gen.radSin.rotate n).scaleR (Laurent.pow 1)
  have ha : AtPower (fun _ t φ => probe n t φ) 0 := by
    refine hr.congr ?_ (fun _ _ _ _ => rfl)
    intros; unfold probe; ring
  exact ha.raise


theorem Express.sum {ι : Type} (s : Finset ι) (f : ι → Coeff) (h : ∀ i, Express (f i)) :
    Express (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have he : (0:Coeff) = (fun _ _ _ => ((0:ℕ):ℝ)) := by funext e t φ; simp
    rw [he]
    exact Express.nat _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem one : Express (1:Coeff) := by
  have he : (1:Coeff) = (fun _ _ _ => ((1:ℕ):ℝ)) := by funext e t φ; simp
  rw [he]
  exact Express.nat _

open Rows MvPolynomial
variable {m : ℕ}

def sample (a : Axis m → ℕ) (i : Axis m) : Coeff := fun _ t φ => signal a t φ i

theorem express_sample (a : Axis m → ℕ) (i : Axis m) : Express (sample a i) :=
  express_probe (a i)

theorem express_value (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) :
    Express (fun e t φ => realValue P e (signal a t φ)) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    simpa [realValue] using Express.constant (Laurent.rat z)
  | add P Q ih ik =>
    convert ih.add ik using 1
    funext e t φ
    simp [realValue]
  | mul_X P i ih =>
    cases i with
    | none =>
      have hh := ih.mul (Express.constant Laurent.param)
      convert hh using 1
      funext e t φ
      simp [realValue]
    | some i =>
      have hh := ih.mul (express_sample a i)
      convert hh using 1
      funext e t φ
      simp [realValue, sample]

theorem express_size (a : Axis m → ℕ) :
    Express (fun _ t φ => size (signal a t φ)) := by
  have hs := one.add (Express.sum Finset.univ (fun i => (sample a i)^2)
    (fun i => (express_sample a i).pow 2))
  convert hs using 1
  funext e t φ
  simp [size, sample, Finset.sum_apply]

theorem express_error (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) :
    Express (fun e t φ => error (realValue P e) (signal a t φ)) := by
  let f : Axis m → Coeff := fun i _ t φ => cos (c * probe (a i) t φ)
  have hh : ∀ i, Express (1 - f i) :=
    fun i => one.sub ⟨5,by decide,cosine_probe (a i)⟩
  have hs := ((express_value P a).pow 2).add (Express.sum Finset.univ _ hh)
  convert hs using 1
  funext e t φ
  simp [error, f, signal, probe, c, Finset.sum_apply]

/-- The entire radial score, including the outside linear term, lies
in the generated family after multiplication by a single power of c.
Neither the power nor the Lie expression depends on the input index. -/
theorem synthesis (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      Gen (fun e t x φ => c^M * test P a D e t x φ) 0 := by
  have hs := (express_size a).pow 4
  have hA := (hs.sub (Express.constant (Laurent.pow 2))).sub
    ((express_error P a).scale (Laurent.pow D))
  have hB := ((one.add ((express_sample a none).pow 2)).mul hs).neg
  obtain ⟨k,_,hA⟩ := hA
  obtain ⟨l,_,hB⟩ := hB
  let u := max k l
  have hr := AtPower.raise (hA.lift (le_max_left _ _ : k ≤ u))
  have ht := (hB.lift (le_max_right _ _ : l ≤ u)).linear
  unfold AtPower at hr
  refine ⟨u+1,by omega,(hr.add ht).congr ?_ (by intros; simp)⟩
  intro e t x φ
  simp only [Pi.add_apply,Pi.mul_apply,Pi.one_apply,
    Pi.pow_apply,Pi.neg_apply,Pi.sub_apply, sample, test, score]
  ring

end Stability.Pulses.Lie
