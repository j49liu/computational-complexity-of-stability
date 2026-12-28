import Stability.Section08.TensorFinal

/-! # A rotating extension of the angular data in Theorem 8.2

The two vector blocks X and Y rotate at unit speed with the scalars a,b.
Their readout Z = a X + b Y follows the old equation at a constant speed.
The squared reward has the same speed multiplier, even when it vanishes.
The rotation prevents an equilibrium on the new sphere.
-/

noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff

variable {n k : ℕ} {J : Type} [Fintype J]

theorem sq_split {x : V (Fin n)} (h : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ u, sq u = 1 ∧ x = r • u := by
  have hq := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr h) 2) (norm_le_sq x)
  have hr := Real.sqrt_pos.mpr hq
  refine ⟨_,hr,(√(sq x))⁻¹ • x,?_,(smul_inv_smul₀ hr.ne' x).symm⟩
  rw [sq_scale,inv_pow,Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']

namespace Spin

/-- The two orders make the angular velocity of a vector of length r
proportional to r^(2k), just as for the squared reward. -/
structure Data (S : Sphere n J) (k : ℕ) where
  pos : 0 < k
  tcode : Code (2*k+1) S.T
  fcode : Code k S.factors

theorem data (S : Sphere n J) : ∃ k, Nonempty (Data S k) := by
  obtain ⟨a,ha⟩ := eventual_order S.tform S.todd
  obtain ⟨b,hb⟩ := eventual_order S.fform S.fodd
  let k := 2*(a+b)+1
  have ho : Odd k := ⟨_,rfl⟩
  obtain ⟨A⟩ := code_exists (ha (2*k+1) (by dsimp [k]; omega) ⟨k,rfl⟩)
  obtain ⟨B⟩ := code_exists (hb k (by dsimp [k]; omega) ho)
  exact ⟨k,⟨⟨by dsimp [k]; omega,A,B⟩⟩⟩

theorem mono_scale (r : ℝ) (x : V (Fin n)) :
    mono (k := k) (r • x) = r^k • mono x := by
  funext w
  simp [mono,Finset.prod_mul_distrib]

theorem mono_form (w : Word n k) : RatForm (fun _ x => mono x w) := by
  refine ⟨∏ i, MvPolynomial.X (some (w i)),fun e x => ?_⟩
  simp [run,mono]

abbrev Slots (n : ℕ) := Bool ⊕ (Fin n ⊕ Fin n)
abbrev N (n : ℕ) := 2*n+2
abbrev Point (n : ℕ) := V (Fin (N n))
def slot (n : ℕ) : Slots n ≃ Fin (N n) :=
  Fintype.equivFinOfCardEq (by simp [Slots,N]; omega)

def A (z : Point n) := z (slot n (.inl true))
def B (z : Point n) := z (slot n (.inl false))
def X (z : Point n) (i : Fin n) := z (slot n (.inr (.inl i)))
def Y (z : Point n) (i : Fin n) := z (slot n (.inr (.inr i)))
def put (a b : ℝ) (x y : V (Fin n)) : Point n :=
  Sum.elim (fun j : Bool => cond j a b) (Sum.elim x y) ∘ (slot n).symm

variable {a b : ℝ} {x y : V (Fin n)}
@[simp] theorem putA : A (put a b x y) = a := by simp [A,put]
@[simp] theorem putB : B (put a b x y) = b := by simp [B,put]
@[simp] theorem putX : X (put a b x y) = x := by funext i; simp [X,put]
@[simp] theorem putY : Y (put a b x y) = y := by funext i; simp [Y,put]

@[simp] theorem rebuild (z : Point n) : put (A z) (B z) (X z) (Y z) = z := by
  funext i
  obtain ⟨j,rfl⟩ := (slot n).surjective i
  rcases j with (_|_)|i|i <;> simp [A,B,X,Y,put]

@[simp] theorem azero : A (0 : Point n) = 0 := rfl
@[simp] theorem bzero : B (0 : Point n) = 0 := rfl
@[simp] theorem xzero : X (0 : Point n) = 0 := rfl
@[simp] theorem yzero : Y (0 : Point n) = 0 := rfl

theorem put_sq (a b : ℝ) (x y : V (Fin n)) :
    sq (put a b x y) = a^2 + b^2 + (sq x + sq y) := by
  rw [sq,← Equiv.sum_comp (slot n) (fun i => put a b x y i ^ 2),
    Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sum_type]
  simp [put,sq]

theorem put_deriv {a b : ℝ → ℝ} {x y : ℝ → V (Fin n)} {r s t : ℝ}
    {u v : V (Fin n)} (ha : HasDerivAt a r t) (hb : HasDerivAt b s t)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun h => put (a h) (b h) (x h) (y h)) (put r s u v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  obtain ⟨j,rfl⟩ := (slot n).surjective i
  rcases j with (_|_)|i|i <;> simp only [put,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Bool.cond_false,Bool.cond_true]
  · exact hb
  · exact ha
  · exact hasDerivAt_pi.mp hx i
  · exact hasDerivAt_pi.mp hy i

def Z (z : Point n) := A z • X z + B z • Y z

theorem read_form (i : Fin n) : RatForm (fun _ (z : Point n) => Z z i) :=
  ((RatForm.coord (slot n (.inl true))).mul
    (RatForm.coord (slot n (.inr (.inl i))))).add
    ((RatForm.coord (slot n (.inl false))).mul (RatForm.coord (slot n (.inr (.inr i)))))

theorem Z_neg (z : Point n) : Z (-z) = Z z := by
  funext i
  simp [Z,A,B,X,Y]

namespace Data
variable {S : Sphere n J} (D : Data S k)
def vel (e : ℕ) (x : V (Fin n)) := D.tcode.value e (mono x)
def root (x : V (Fin n)) := D.fcode.value 0 (mono x)
def T (e : ℕ) (z : Point n) : Point n :=
  put (-B z) (A z) (A z • D.vel e (Z z) - Y z) (B z • D.vel e (Z z) + X z)

def factors (z : Point n) : V (J ⊕ J) :=
  Sum.elim (A z • D.root (Z z)) (B z • D.root (Z z))

def R (z : Point n) := sq (D.factors z)

theorem flow_scale (e : ℕ) (r : ℝ) {u : V (Fin n)} (hu : sq u = 1) :
    D.vel e (r • u) = r^(2*k+1) • S.T e u := by
  rw [vel,mono_scale,D.tcode.scale,D.tcode.correct e u hu]

theorem factors_scale (r : ℝ) {u : V (Fin n)} (hu : sq u = 1) :
    D.root (r • u) = r^k • S.factors 0 u := by
  rw [root,mono_scale,D.fcode.scale,D.fcode.correct 0 u hu]

theorem reward (z : Point n) :
    D.R z = (A z ^ 2 + B z ^ 2) * sq (D.root (Z z)) := by
  rw [R,sq,Fintype.sum_sum_type]
  change sq (A z • D.root (Z z)) + sq (B z • D.root (Z z)) = _
  rw [sq_scale,sq_scale,add_mul]

theorem never (e : ℕ) (z : Point n) (hz : sq z = 1) : D.T e z ≠ 0 := by
  intro he
  have ha : A z = 0 := by simpa [T] using congrArg B he
  have hb : B z = 0 := by simpa [T] using congrArg A he
  have hx : X z = 0 := by simpa [T,hb] using congrArg Y he
  have hy : Y z = 0 := by simpa [T,ha] using congrArg X he
  have hh := put_sq (A z) (B z) (X z) (Y z)
  rw [rebuild,hz,ha,hb,hx,hy] at hh
  norm_num [sq] at hh

theorem tform (i : Fin (N n)) : RatForm (fun e z => D.T e z i) := by
  have ha : RatForm (fun _ (z : Point n) => A z) := RatForm.coord _
  have hb : RatForm (fun _ (z : Point n) => B z) := RatForm.coord _
  have hp (j : Fin n) : RatForm (fun e z => D.vel e (Z z) j) :=
    (D.tcode.poly j).comp (z := fun _ z => mono (Z z))
      fun w => (mono_form w).comp (z := fun _ => Z) read_form
  obtain ⟨j,rfl⟩ := (slot n).surjective i
  rcases j with (_|_)|j|j <;> simp only [T,put,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Bool.cond_false,Bool.cond_true]
  · exact ha
  · change RatForm (fun _ z => -B z)
    simpa only [zero_sub] using RatForm.zero.sub hb
  · exact (ha.mul (hp j)).sub (RatForm.coord (slot n (.inr (.inr j))))
  · exact (hb.mul (hp j)).add (RatForm.coord (slot n (.inr (.inl j))))

theorem odd (e : ℕ) (z : Point n) : D.T e (-z) = -D.T e z := by
  funext i
  obtain ⟨j,rfl⟩ := (slot n).surjective i
  rcases j with (_|_)|j|j <;>
    simp [T,put,Z_neg,A,B,X,Y] <;> ring

theorem fform (i : J ⊕ J) : RatForm (fun _ z => D.factors z i) := by
  have ha : RatForm (fun _ (z : Point n) => A z) := RatForm.coord _
  have hb : RatForm (fun _ (z : Point n) => B z) := RatForm.coord _
  have hp (j : J) : RatForm (fun _ z => D.root (Z z) j) := by
    obtain ⟨p,hp⟩ := D.fcode.poly j
    have hq : RatForm (fun _ x => D.fcode.value 0 x j) := by
      refine ⟨MvPolynomial.bind₁ (fun a => Option.elim a 0
        (fun w => MvPolynomial.X (some w))) p,fun e x => ?_⟩
      rw [← hp,run,MvPolynomial.aeval_bind₁]
      congr 2
      funext i
      cases i <;> simp
    exact hq.comp (z := fun _ z => mono (Z z))
      fun w => (mono_form w).comp (z := fun _ => Z) read_form
  rcases i with i|i
  · exact ha.mul (hp i)
  · exact hb.mul (hp i)

theorem fodd (z : Point n) : D.factors (-z) = -D.factors z := by
  funext i
  rcases i with i|i <;> simp [factors,Z_neg,A,B]

end Data
end Spin
end Stability.Uniform.Tensor
