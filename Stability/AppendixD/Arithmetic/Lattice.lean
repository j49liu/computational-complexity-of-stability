import Stability.AppendixD.Arithmetic.Spectrum

/-! Finite fibers for the two tests. The library indexes rows by unpairing
the input of the universal machine. Therefore all columns together, with
their row numbers restored, are exactly the original section. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Rows Pulses MvPolynomial Rates.Universal

variable {m : ℕ}
abbrev Poly (m : ℕ) := MvPolynomial (Vars m) ℤ
abbrev V (m : ℕ) := Axis m → ℝ
abbrev W (m : ℕ) := Option (Axis m) → ℝ

def scaled (u : ℝ) (x : V m) : W m
  | none => u
  | some i => u * x i

structure Homogenizes (P : Poly m) (Q : ℕ → W m → ℝ) (d : ℕ) : Prop where
  polynomial : Scalar.SineRing Q
  spectrum : ∀ h : ℕ → ℝ → W m, (∀ j, Spectral (fun e T => h e T j)) →
    Spectral (fun e T => Q e (h e T))
  identity : ∀ e u x, Q e (scaled u x) = u^d * realValue P e x

/-- The input index is a parameter. Only the other coordinates acquire
the common factor u, which will be 2π when reading a lattice point. -/
theorem homogenize (P : Poly m) : ∃ Q d, Homogenizes P Q d := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨fun _ _ => (z:ℝ),0,.const z,fun _ _ => Spectral.int z,?_⟩
    intro e u x
    simp [realValue]
  | add P R hp hr =>
    obtain ⟨Q,d,hq⟩ := hp
    obtain ⟨S,a,hs⟩ := hr
    refine ⟨fun e x => Q e x * (x none)^a + S e x * (x none)^d,d+a,
      (hq.polynomial.mul ((Scalar.SineRing.coord none).pow a)).add
        (hs.polynomial.mul ((Scalar.SineRing.coord none).pow d)),?_,?_⟩
    · exact fun h hh => ((hq.spectrum h hh).mul ((hh none).pow a)).add
        ((hs.spectrum h hh).mul ((hh none).pow d))
    intro e u x
    rw [hq.identity,hs.identity]
    simp only [scaled,realValue,map_add,pow_add]
    ring
  | mul_X P i hp =>
    obtain ⟨Q,d,hq⟩ := hp
    cases i with
    | none =>
      refine ⟨fun e x => Q e x * e,d,hq.polynomial.mul .param,
        fun h hh => (hq.spectrum h hh).mul .param,?_⟩
      intro e u x
      rw [hq.identity]
      simp [realValue,mul_assoc]
    | some i =>
      refine ⟨fun e x => Q e x * x (some i),d+1,hq.polynomial.mul (.coord _),
        fun h hh => (hq.spectrum h hh).mul (hh (some i)),?_⟩
      intro e u x
      rw [hq.identity]
      simp [realValue,scaled,pow_succ]
      ring

structure Representation (P : Poly m) : Prop where
  labels : ∀ e j x, x ∈ roots P e j → 0 < j
  columns : ∀ e j : ℕ, column '' roots P e (j+1) = {k | U e (Nat.pair j k)}
  rows : ∀ e, FiniteRows e ↔ ∀ j : ℕ, (roots P e (j+1)).Finite

theorem representation : ∃ m, ∃ P : Poly m, Representation P := by
  obtain ⟨m,P,hl,hc,hr⟩ := Rows.polynomial
  exact ⟨m,P,hl,hc,hr⟩

variable {P : Poly m} {e : ℕ}

theorem all_rows (hf : Plane.Index.FiniteSection e) : FiniteRows e := by
  intro j
  exact Set.Finite.preimage (f := Nat.pair j) (fun _ _ _ _ h => by simpa using h) hf

theorem Representation.bounded (hp : Representation P) (hf : Plane.Index.FiniteSection e) :
    ∃ A : ℝ, ∀ h, realValue P e (nearest h) = 0 → ‖nearest h‖ ≤ A := by
  obtain ⟨N,hN⟩ := Set.Finite.bddAbove (s := {k | U e k}) hf
  obtain ⟨A,hA⟩ := bounded_labels P e (hp.labels e) ((hp.rows e).mp (all_rows hf)) (N+1)
  refine ⟨A,fun h hz => hA h ?_ hz⟩
  rw [Rows.lattice,Int.cast_eq_zero] at hz
  have hx : unpack h ∈ roots P e (round (h none)) := hz
  have hj := hp.labels _ _ _ hx
  obtain ⟨j,hj'⟩ : ∃ j : ℕ, round (h none) = (j:ℤ)+1 :=
    ⟨(round (h none)-1).toNat,by omega⟩
  rw [hj'] at hx
  have hx' : column (unpack h) ∈ column '' roots P e (j+1) := ⟨_,hx,rfl⟩
  rw [hp.columns] at hx'
  have hjn : j ≤ N := (Nat.left_le_pair j _).trans (hN hx')
  simp only [nearest,hj',Int.cast_add,Int.cast_natCast,Int.cast_one,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ j + 1)]
  exact_mod_cast Nat.add_le_add_right hjn 1

theorem Representation.unbounded (hp : Representation P) (hf : ¬ Plane.Index.FiniteSection e)
    (M : ℝ) :
    ∃ (j : ℤ) (x : Input m), x ∈ roots P e j ∧ M ≤ ‖vector j x‖ := by
  by_contra! hn
  obtain ⟨N,hN⟩ := exists_nat_gt M
  have hf' : FiniteRows e := by
    rw [hp.rows]
    intro j
    by_contra hb
    obtain ⟨x,hx,hx'⟩ := large_root P e (j+1) hb M
    exact (hn _ x hx).not_ge hx'
  apply hf
  refine ((Set.finite_Iic N).biUnion fun j _ => (hf' j).image (Nat.pair j)).subset ?_
  intro k hk
  obtain ⟨⟨j,l⟩,rfl⟩ := Nat.pairEquiv.surjective k
  change U e (Nat.pair j l) at hk
  have hl : l ∈ column '' roots P e (j+1) := by rw [hp.columns]; exact hk
  obtain ⟨x,hx,-⟩ := hl
  have h := (norm_le_pi_norm (vector (j+1) x) none).trans_lt ((hn _ x hx).trans hN)
  change ‖(((j:ℤ)+1:ℤ):ℝ)‖ < (N:ℝ) at h
  rw [Real.norm_eq_abs,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (by positivity)] at h
  have hJN : j+1 < N := by exact_mod_cast h
  exact Set.mem_iUnion₂.mpr ⟨j,show j ≤ N by omega,l,hk,rfl⟩

end Stability.Isolation.Arithmetic
