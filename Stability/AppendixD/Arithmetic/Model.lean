import Stability.AppendixD.Arithmetic.Lattice
import Stability.AppendixD.Arithmetic.Tuning

/-! We take consecutive powers of S = T^(3N), a faster parameter than
the one used to measure the size of the integer tuple. This variant of
the two-phase test needs only the cubic error estimate for sine. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Real Pulses Filter

def rank {ι : Type} [Fintype ι] (i : Option ι) := (Fintype.equivFin _ i).val
def base (ι : Type) [Fintype ι] := 8 * Fintype.card (Option ι) + 16
def exponent {ι : Type} [Fintype ι] (i : Option ι) := base ι + 8 * (rank i + 1)
def freq {ι : Type} [Fintype ι] (N : ℕ) (i : Option ι) := 3*N * (exponent i+1)
def fast (N : ℕ) (T : ℝ) := T^(3*N)

variable {ι : Type} [Fintype ι] {N : ℕ}

theorem exponent_le (i : Option ι) : exponent i + 8 ≤ 2 * base ι := by
  have hi : rank i < Fintype.card (Option ι) := (Fintype.equivFin _ i).isLt
  unfold exponent base
  omega

theorem freq_pos (hN : 0 < N) (i : Option ι) : 0 < freq N i := by
  unfold freq
  positivity

theorem freq_gap (hN : 0 < N) (i j : Option ι) (h : rank i < rank j) :
    freq N i + (12*N) + 1 ≤ freq N j := by
  have hstep : exponent i + 1 + 8 ≤ exponent j + 1 := by unfold exponent; omega
  have hh := Nat.mul_le_mul_left (3*N) hstep
  rw [Nat.mul_add _ _ 8] at hh
  unfold freq
  omega

theorem freq_min (hN : 0 < N) (i : Option ι) :
    (3*N) * (base ι + 6) + 1 ≤ freq N i := by
  have hstep : base ι + 6 + 1 ≤ exponent i + 1 := by unfold exponent; omega
  have hh := Nat.mul_le_mul_left (3*N) hstep
  rw [Nat.mul_add _ _ 1] at hh
  unfold freq
  omega

def low (i : ι) (N : ℕ) (T : ℝ) := fast N T ^ (exponent (some i) + 1)

def high (i : ι) (N : ℕ) (T : ℝ) :=
  ((exponent (some i):ℝ)+1) * fast N T ^ (exponent (some i) + 2)

def readout (N : ℕ) (T : ℝ) (i : ι) :=
  ((exponent (some i):ℝ)+2) * fast N T * sin (2 * π * low i N T)

def gap (x : ℝ) := 1 - cos (2 * π * x)

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := sub_nonneg.mpr (cos_le_one _)

def initial (ι : Type) [Fintype ι] (N : ℕ) (T : ℝ) :=
  T ^ (2 * (3*N * (base ι + 1))) * gap (fast N T)

def localCost (i : ι) (N : ℕ) (T : ℝ) :=
  T ^ (4*N) * gap (low i N T) + T ^ (6*N) * gap (high i N T)

def cost (Q : ℕ → (ι → ℝ) → ℝ) (N e : ℕ) (T : ℝ) :=
  (T * Q e (readout N T))^2 + initial ι N T + ∑ i : ι, localCost i N T

theorem initial_nonneg (ι : Type) [Fintype ι] (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ initial ι N T := mul_nonneg (by positivity) (gap_nonneg _)

theorem localCost_nonneg (i : ι) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ localCost i N T :=
  add_nonneg (mul_nonneg (by positivity) (gap_nonneg _))
    (mul_nonneg (by positivity) (gap_nonneg _))

theorem cost_nonneg (Q : ℕ → (ι → ℝ) → ℝ) (N e : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ cost Q N e T := add_nonneg
  (add_nonneg (sq_nonneg _) (initial_nonneg _ _ hT))
  (Finset.sum_nonneg fun i _ => localCost_nonneg i _ hT)

variable {m : ℕ}

abbrev Channel (m : ℕ) := Option (Rows.Axis m)
def mass (m N : ℕ) (T : ℝ) := size (readout N T : Channel m → ℝ) / T

def free (m N : ℕ) (T : ℝ) := sin (2 * π * T ^ freq N (none : Option (Channel m)))

def B (Q : ℕ → W m → ℝ) (N e : ℕ) (T : ℝ) :=
  4 * ((mass m N T - 1)^2 +
    (readout N T (none : Channel m) - 6 - free m N T)^2 + cost Q N e T)

def G (Q : ℕ → W m → ℝ) (N e : ℕ) (T : ℝ) :=
  (1 - (readout N T (none : Channel m) - 6)^2) * mass m N T -
    (1 + readout N T (some none : Channel m)^2) * mass m N T ^ 2 - cost Q N e T

theorem spectral_low (i : ι) (hN : 0 < N) :
    Spectral (fun _ T => gap (low i N T)) := by
  unfold gap low fast
  simp only [← pow_mul]
  exact Spectral.one.sub (.cosine (freq_pos hN _))

theorem spectral_high (i : ι) (hN : 0 < N) :
    Spectral (fun _ T => gap (high i N T)) := by
  unfold gap high fast
  simp only [← pow_mul]
  apply Spectral.one.sub
  simpa only [Nat.cast_add,Nat.cast_one] using Spectral.cosPower (exponent (some i)+1)
    (a := 3*N*(exponent (some i)+2)) (by positivity)

theorem spectral_readout (hN : 0 < N) (i : ι) :
    Spectral (fun _ T => readout N T i) := by
  have h : Spectral (fun _ _ => (exponent (some i):ℝ)+2) := by
    simpa using Spectral.nat (exponent (some i) + 2)
  unfold readout low fast
  simp only [← pow_mul]
  exact (h.mul (.pow .time _)).mul (.sine (freq_pos hN _))

theorem spectral_cost {P : Poly m} {Q : ℕ → W m → ℝ} {d : ℕ}
    (hq : Homogenizes P Q d) (hN : 0 < N) : Spectral (cost Q N) := by
  have ho := hq.spectrum (fun _ T => readout N T) (spectral_readout hN)
  have hi : Spectral (fun _ T => initial (Channel m) N T) :=
    (Spectral.time.pow _).mul (.sub .one (.cosine (show 0 < 3*N by positivity)))
  have hl (i : Channel m) : Spectral (fun _ T => localCost i N T) :=
    ((Spectral.time.pow _).mul (spectral_low i hN)).add
      ((Spectral.time.pow _).mul (spectral_high i hN))
  exact (((Spectral.time.mul ho).pow 2).add hi).add
    (Spectral.sum (f := fun _ T i => localCost i N T) hl)

theorem spectral_mass (m : ℕ) (hN : 0 < N) : Spectral (fun _ T => mass m N T) := by
  have hs := Spectral.sum (f := fun _ T i => (readout N T (i : Channel m)) ^ 2)
    (fun i => (spectral_readout hN i).pow 2)
  unfold mass size
  simp only [div_eq_mul_inv]
  exact (Spectral.one.add hs).mul .invTime

theorem spectral_tests {P : Poly m} {Q : ℕ → W m → ℝ} {d : ℕ}
    (hq : Homogenizes P Q d) (hN : 0 < N) :
    Spectral (B Q N) ∧ Spectral (G Q N) := by
  have hs := spectral_mass m hN
  have he := spectral_cost hq hN
  have h₀ := spectral_readout hN (none : Channel m)
  have h₁ := spectral_readout hN (some none : Channel m)
  have h₄ : Spectral (fun _ _ => 4) := by simpa using Spectral.nat 4
  have h₆ : Spectral (fun _ _ => 6) := by simpa using Spectral.nat 6
  have hf : Spectral (fun _ T => free m N T) := Spectral.sine (freq_pos hN _)
  exact ⟨h₄.mul ((((hs.sub .one).pow 2).add (((h₀.sub h₆).sub hf).pow 2)).add he),
    ((((Spectral.one.sub ((h₀.sub h₆).pow 2)).mul hs).sub
      ((Spectral.one.add (h₁.pow 2)).mul (hs.pow 2))).sub he)⟩

end Stability.Isolation.Arithmetic
