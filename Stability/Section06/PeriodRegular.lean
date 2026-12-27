import Stability.Section06.PeriodInterpolate

/-! # Rational expressions with a common regular domain -/
noncomputable section
namespace Stability.Period.Routing
open Set

variable {ι : Type}
abbrev Point (ι : Type) := ι → ℝ
def read (p : MvPolynomial ι ℚ) (x : Point ι) :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x p

theorem read_smooth [Fintype ι] (p : MvPolynomial ι ℚ) (x : Point ι) : ContDiffAt ℝ 1 (read p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : read (MvPolynomial.C a : MvPolynomial ι ℚ) = fun _ => (a:ℝ) := by
      funext y
      simp [read]
    rw [he]
    exact contDiffAt_const
  | add p q hp hq =>
    rw [show read (p+q) = fun z => read p z + read q z by funext z; simp [read]]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show read (p*MvPolynomial.X i) = fun z => read p z * z i by funext z; simp [read]]
    exact hp.mul (by fun_prop)

variable {K : Set (Point ι)} {f g a b x y t : Point ι → ℝ}

/-- One quotient of rational-coefficient polynomials, valid near
every point of K with its denominator nonzero there. -/
def Regular (K : Set (Point ι)) (f : Point ι → ℝ) : Prop :=
  ∃ p q : MvPolynomial ι ℚ, ∀ z ∈ K, ∀ᶠ u in nhds z, read q u ≠ 0 ∧ f u * read q u = read p u

namespace Regular

theorem smooth [Fintype ι] (h : Regular K f) {z : Point ι} (hz : z ∈ K) : ContDiffAt ℝ 1 f z := by
  obtain ⟨p,q,hh⟩ := h
  apply ((read_smooth p z).div (read_smooth q z) (hh z hz).self_of_nhds.1).congr_of_eventuallyEq
  filter_upwards [hh z hz] with w hw
  exact (eq_div_iff hw.1).mpr hw.2

theorem poly (p : MvPolynomial ι ℚ) : Regular K (read p) :=
  ⟨p,1,fun _ _ => Filter.Eventually.of_forall fun _ => by simp [read]⟩

theorem coord (i : ι) : Regular K (fun z => z i) := by
  rw [show (fun z : Point ι => z i) = read (MvPolynomial.X i) by funext z; simp [read]]
  exact poly _

theorem nat (n : ℕ) : Regular K (fun _ => (n:ℝ)) := by
  rw [show (fun _ : Point ι => (n:ℝ)) = read (n : MvPolynomial ι ℚ) by funext z; simp [read]]
  exact poly _

theorem add (h : Regular K f) (k : Regular K g) : Regular K (fun z => f z + g z) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*s+r*q,q*s,?_⟩
  intro z hz
  filter_upwards [hp z hz,hr z hz] with u hu hv
  unfold read at *
  simp only [map_add,map_mul]
  refine ⟨mul_ne_zero hu.1 hv.1,?_⟩
  rw [← hu.2,← hv.2]
  ring

theorem neg (h : Regular K f) : Regular K (fun z => -f z) := by
  obtain ⟨p,q,hp⟩ := h
  refine ⟨-p,q,?_⟩
  intro z hz
  filter_upwards [hp z hz] with u hu
  exact ⟨hu.1,by unfold read at *; rw [map_neg,neg_mul,hu.2]⟩

theorem sub (h : Regular K f) (k : Regular K g) : Regular K (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Regular K f) (k : Regular K g) : Regular K (fun z => f z * g z) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*r,q*s,?_⟩
  intro z hz
  filter_upwards [hp z hz,hr z hz] with u hu hv
  unfold read at *
  rw [map_mul,map_mul]
  exact ⟨mul_ne_zero hu.1 hv.1,by rw [← hu.2,← hv.2]; ring⟩

theorem pow (h : Regular K f) (n : ℕ) : Regular K (fun z => f z ^ n) := by
  obtain ⟨p,q,hp⟩ := h
  refine ⟨p^n,q^n,?_⟩
  intro z hz
  filter_upwards [hp z hz] with u hu
  unfold read at *
  rw [map_pow,map_pow]
  exact ⟨pow_ne_zero _ hu.1,by rw [← hu.2,mul_pow]⟩

theorem inv [Fintype ι] (h : Regular K f) (hn : ∀ z ∈ K, f z ≠ 0) : Regular K (fun z => (f z)⁻¹) := by
  have hc (z) (hz : z ∈ K) := (h.smooth hz).continuousAt.eventually_ne (hn z hz)
  obtain ⟨p,q,hp⟩ := h
  refine ⟨q,p,?_⟩
  intro z hz
  filter_upwards [hp z hz,hc z hz] with u hu hv
  rw [← hu.2,inv_mul_cancel_left₀ hv]
  exact ⟨mul_ne_zero hv hu.1,rfl⟩

theorem div [Fintype ι] (h : Regular K f) (k : Regular K g) (hn : ∀ z ∈ K, g z ≠ 0) :
    Regular K (fun z => f z / g z) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv hn)

theorem two : Regular K (fun _ => 2) := by simpa using nat (K := K) 2
theorem one : Regular K (fun _ => 1) := by simpa using nat (K := K) 1
theorem zero : Regular K (fun _ => 0) := by simpa using nat (K := K) 0
theorem four : Regular K (fun _ => 4) := by simpa using nat (K := K) 4

variable [Fintype ι]

theorem interp (ha : Regular K a) (hb : Regular K b) (hx : Regular K x)
    (hy : Regular K y) (ht : Regular K t) (hn : ∀ z ∈ K, Sep (a z) (b z)) :
    Regular K (fun z => interpolate (a z) (b z) (x z) (y z) (t z)) :=
  ((((hb.pow 2).mul hx).add ((ha.pow 2).mul hy)).div ((ha.pow 2).add (hb.pow 2))
    (fun z hz => (hn z hz).ne')).add ((ha.mul hb).mul ht)

theorem left' (ha : Regular K a) (hb : Regular K b) (hx : Regular K x)
    (hy : Regular K y) (ht : Regular K t) (hn : ∀ z ∈ K, Sep (a z) (b z)) :
    Regular K (fun z => left (a z) (b z) (x z) (y z) (t z)) :=
  ((ha.mul (hy.sub hx)).div ((ha.pow 2).add (hb.pow 2))
    (fun z hz => (hn z hz).ne')).add (hb.mul ht)

theorem right' (ha : Regular K a) (hb : Regular K b) (hx : Regular K x)
    (hy : Regular K y) (ht : Regular K t) (hn : ∀ z ∈ K, Sep (a z) (b z)) :
    Regular K (fun z => right (a z) (b z) (x z) (y z) (t z)) :=
  ((hb.mul (hx.sub hy)).div ((ha.pow 2).add (hb.pow 2))
    (fun z hz => (hn z hz).ne')).add (ha.mul ht)

end Regular
end Stability.Period.Routing
