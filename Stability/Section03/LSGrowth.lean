import Stability.Section03.LSLists

/-! Uniform polynomial bounds for the clock construction. The filter
lets the input and initial radius grow up to T. The angle is arbitrary,
and the small parameter lies in an open interval of inverse-power size. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real

structure Input where
  e : ℕ
  t : Time
  x : State

def Input.T (p : Input) : ℝ := p.t.val

theorem Input.pos (p : Input) : 0 < p.T := p.t.property

abbrev Sample := Input × ℝ
abbrev Law := Input → ℝ → ℝ

def Zone (n : ℕ) (z : Sample) :=
  n+2 ≤ z.1.T ∧ z.1.e ≤ z.1.T ∧ |z.1.x.1| ≤ z.1.T ∧ |z.2| < (z.1.T^n)⁻¹

theorem Zone.mono {i j : ℕ} {z : Sample} (h : Zone j z) (hle : i ≤ j) : Zone i z := by
  obtain ⟨ht,he,hx,hε⟩ := h
  have hT : 1 ≤ z.1.T := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨by linarith [show (i:ℝ) ≤ j by exact_mod_cast hle],he,hx,
    hε.trans_le (by
      simpa [one_div] using one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hT) _)
        (pow_le_pow_right₀ hT hle))⟩

def regime : Filter Sample where
  sets := {s | ∃ n, ∀ z, Zone n z → z ∈ s}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨i,hi⟩ h
    exact ⟨i,fun z hz => h (hi z hz)⟩
  inter_sets := by
    rintro s t ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j,fun z hz =>
      ⟨hi z (hz.mono (le_max_left _ _)),hj z (hz.mono (le_max_right _ _))⟩⟩

theorem occurs (n : ℕ) : ∀ᶠ z in regime, Zone n z := ⟨n,fun _ h => h⟩

theorem large (a : ℝ) : ∀ᶠ z in regime, a ≤ z.1.T := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  filter_upwards [occurs n] with z hz
  linarith [hz.1]

theorem localize {P : Sample → Prop} (h : ∀ᶠ z in regime, P z) :
    ∀ᶠ z in regime, ∀ᶠ r in 𝓝 z.2, P (z.1,r) := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [occurs n] with z hz
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hz.2.2.2)] with r hr
  exact hn _ ⟨hz.1,hz.2.1,hz.2.2.1,hr⟩

def PolyBound (f : Law) := ∃ n : ℕ, ∀ᶠ z in regime, |f z.1 z.2| ≤ z.1.T^n

variable {f g : Law}

theorem PolyBound.of_bound {A : ℝ}
    (h : ∀ᶠ z in regime, |f z.1 z.2| ≤ A) : PolyBound f := by
  refine ⟨1,?_⟩
  filter_upwards [h,large A] with z h₁ h₂
  simpa using h₁.trans h₂

theorem PolyBound.const (c : ℝ) : PolyBound (fun _ _ => c) :=
  of_bound (A := |c|) (Eventually.of_forall fun _ => le_rfl)

theorem PolyBound.congr (h : PolyBound f)
    (he : ∀ᶠ z in regime, f z.1 z.2 = g z.1 z.2) : PolyBound g := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,(hn.and he).mono fun z hz => hz.2 ▸ hz.1⟩

theorem PolyBound.mul (h : PolyBound f) (k : PolyBound g) : PolyBound (f*g) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  refine ⟨n+m,?_⟩
  filter_upwards [hn,hm] with z h₁ h₂
  simp only [Pi.mul_apply,abs_mul,pow_add]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (pow_nonneg z.1.pos.le n)

theorem PolyBound.add (h : PolyBound f) (k : PolyBound g) : PolyBound (f+g) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  refine ⟨max n m + 1,?_⟩
  filter_upwards [hn,hm,large 2] with z h₁ h₂ ht
  have ht' : 1 ≤ z.1.T := by linarith
  simp only [Pi.add_apply,pow_succ]
  apply (abs_add_le _ _).trans
  linarith [h₁.trans (pow_le_pow_right₀ ht' (le_max_left n m)),
    h₂.trans (pow_le_pow_right₀ ht' (le_max_right n m)),
    mul_le_mul_of_nonneg_left ht (pow_nonneg z.1.pos.le (max n m))]

theorem PolyBound.neg (h : PolyBound f) : PolyBound (-f) := by
  simpa [PolyBound] using h

theorem Legal.bound {a : Factor} (h : Legal a) :
    PolyBound (fun p _ => a p.e p.t) := by
  induction h with
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | base h =>
    cases h with
    | rat q => exact PolyBound.const _
    | param =>
      refine ⟨1,?_⟩
      filter_upwards [occurs 0] with z hz
      simpa using hz.2.1
    | pow n =>
      refine ⟨n,Eventually.of_forall fun z => ?_⟩
      exact (abs_of_nonneg (pow_nonneg z.1.pos.le n)).le
    | inv n =>
      apply PolyBound.of_bound (A := 1)
      filter_upwards [large 1] with z hz
      change |(z.1.T^n)⁻¹| ≤ 1
      rw [abs_of_pos (inv_pos.mpr (pow_pos z.1.pos n))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)

def eps : Law := fun _ ε => ε

theorem epsilon_bound : PolyBound eps := by
  refine ⟨0,?_⟩
  filter_upwards [occurs 0] with z hz
  simpa [eps] using hz.2.2.2.le

theorem PolyBound.shrink (h : PolyBound f) (d : ℕ) :
    ∀ᶠ z in regime, |f z.1 z.2 * z.2| < (z.1.T^d)⁻¹ := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [hn,occurs (n+d)] with z hf hz
  have ht := z.1.pos
  rw [abs_mul]
  calc
    _ ≤ z.1.T^n * |z.2| := mul_le_mul_of_nonneg_right hf (abs_nonneg _)
    _ < z.1.T^n * (z.1.T^(n+d))⁻¹ :=
      mul_lt_mul_of_pos_left hz.2.2.2 (pow_pos ht _)
    _ = _ := by rw [pow_add]; field_simp

end Stability.Pulses.Word
