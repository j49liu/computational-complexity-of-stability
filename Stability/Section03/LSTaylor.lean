import Stability.Section03.LSJets

/-! Uniform Taylor remainder on shrinking parameter intervals. Only
the highest derivative needs a bound, so the polynomial of lower order
can have coefficients depending arbitrarily on the other inputs. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Set ContDiff

theorem segment {P : Sample → Prop} (h : ∀ᶠ z in regime, P z) :
    ∀ᶠ z in regime, ∀ s : ℝ, |s| ≤ |z.2| → P (z.1,s) := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [occurs n] with z hz
  exact fun s hs => hn _ ⟨hz.1,hz.2.1,hz.2.2.1,hs.trans_lt hz.2.2.2⟩

theorem at_zero {P : Sample → Prop} (h : ∀ᶠ z in regime, P z) :
    ∀ᶠ z in regime, ∀ᶠ s in 𝓝 (0:ℝ), P (z.1,s) :=
  (segment (localize h)).mono fun _ h => h 0 (by simp)

def Highest : ℕ → Law → Prop
  | 0,f => PolyBound f
  | n+1,f => ∃ g, Dlaw f g ∧ Highest n g

variable {f g : Law} {n : ℕ}

theorem Jet.highest (h : Jet n f) : Highest n f := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,g,hd,hg⟩ := h
    exact ⟨g,hd,ih hg⟩

theorem Highest.sub (h : Highest n f) (k : Highest n g) : Highest n (f-g) := by
  induction n generalizing f g with
  | zero =>
    rw [sub_eq_add_neg]
    exact PolyBound.add h (PolyBound.neg k)
  | succ n ih =>
    obtain ⟨F,hF,hF'⟩ := h
    obtain ⟨G,hG,hG'⟩ := k
    exact ⟨F-G,(hF.and hG).mono (fun z hz => hz.1.sub hz.2),ih hF' hG'⟩

theorem monomial_highest (n : ℕ) (a : Input → ℝ) :
    Highest (n+1) (fun p r => r^n * a p) := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ _ => 0,Eventually.of_forall (fun z => ?_),PolyBound.const 0⟩
    simpa using (hasDerivAt_const z.2 (a z.1))
  | succ n ih =>
    refine ⟨_,?_,ih (fun p => (↑(n+1:ℕ)) * a p)⟩
    refine Eventually.of_forall fun z => ?_
    convert (((hasDerivAt_id' z.2).pow (n+1)).mul_const (a z.1)) using 1
    simp only [Nat.add_sub_cancel,mul_one]
    ring

def Vanishes (n : ℕ) (f : Law) :=
  ∀ᶠ z in regime, ∃ A : ℝ → ℝ, ContDiffAt ℝ ∞ A 0 ∧
    ∀ᶠ s in 𝓝 (0:ℝ), f z.1 s = s^n * A s

theorem vanish_deriv (h : Vanishes (n+1) f) (hd : Dlaw f g) : Vanishes n g := by
  filter_upwards [h,at_zero hd] with z hz hh
  obtain ⟨A,hA,he⟩ := hz
  refine ⟨fun r => ↑(n+1:ℕ) * A r + r * deriv A r,?_,?_⟩
  · exact (contDiffAt_const.mul hA).add
      (contDiffAt_id.mul ((hA.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiffAt_const (c := (1:ℝ)))))
  have ha : ∀ᶠ r in 𝓝 0, DifferentiableAt ℝ A r :=
    ((hA.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  filter_upwards [hh,he.eventually_nhds,ha] with s hs hse hsa
  have hg := (((hasDerivAt_id' s).pow (n+1)).mul hsa.hasDerivAt).congr_of_eventuallyEq hse
  rw [hs.unique hg]
  simp only [Nat.add_sub_cancel,mul_one,Pi.pow_apply,pow_succ]
  ring

theorem Highest.estimate (h : Highest n f) (hv : Vanishes n f) :
    ∃ K : ℕ, ∀ᶠ z in regime, 0 ≤ z.2 → |f z.1 z.2| ≤ z.1.T^K * z.2^n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨K,hK⟩ := h
    exact ⟨K,hK.mono fun z hz _ => by simpa using hz⟩
  | succ n ih =>
    obtain ⟨g,hd,hg⟩ := h
    obtain ⟨K,hK⟩ := ih hg (vanish_deriv hv hd)
    refine ⟨K,?_⟩
    filter_upwards [segment hK,segment hd,hv] with z hk hd' hz
    intro hpos
    obtain ⟨A,_,hA⟩ := hz
    have hz₀ : f z.1 0 = 0 := by simpa using hA.self_of_nhds
    rcases hpos.eq_or_lt with he|hlt
    · simp [← he,hz₀]
    have hs {r} (h : r ∈ Icc (0:ℝ) z.2) : |r| ≤ |z.2| := by
      rw [abs_of_nonneg h.1,abs_of_pos hlt]; exact h.2
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (f z.1) (g z.1) hlt
      (fun s ht => (hd' s (hs ht)).continuousAt.continuousWithinAt)
      (fun s ht => hd' s (hs (Ioo_subset_Icc_self ht)))
    rw [hz₀,sub_zero,sub_zero,eq_div_iff hlt.ne'] at he
    rw [← he,abs_mul,abs_of_pos hlt,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((hk r (hs (Ioo_subset_Icc_self hr)) hr.1.le).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le n)
          (pow_nonneg z.1.pos.le K))) hlt.le

end Stability.Pulses.Word
