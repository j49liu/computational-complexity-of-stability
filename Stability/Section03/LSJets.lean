import Stability.Section03.LSGrowth

/-! Polynomial bounds to arbitrary finite derivative order in ε.
Derivatives are accompanied by actual differentiability on a single
inverse-power neighborhood of zero, uniform in the other variables. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real

def Dlaw (f g : Law) :=
  ∀ᶠ z in regime, HasDerivAt (f z.1) (g z.1 z.2) z.2

def Jet : ℕ → Law → Prop
  | 0,f => PolyBound f
  | n+1,f => PolyBound f ∧ ∃ g, Dlaw f g ∧ Jet n g

def Tame (f : Law) := ∀ n, Jet n f

variable {f g : Law} {n : ℕ}

theorem Jet.bound (h : Jet n f) : PolyBound f := by
  cases n
  · exact h
  · exact h.1

theorem Jet.lower (h : Jet (n+1) f) : Jet n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨hb,g,hd,hg⟩ := h
    exact ⟨hb,g,hd,ih hg⟩

theorem Jet.add (h : Jet n f) (k : Jet n g) : Jet n (f+g) := by
  induction n generalizing f g with
  | zero => exact h.bound.add k.bound
  | succ n ih =>
    obtain ⟨hf,F,hF,hF'⟩ := h
    obtain ⟨hg,G,hG,hG'⟩ := k
    refine ⟨hf.add hg,F+G,?_,ih hF' hG'⟩
    exact (hF.and hG).mono fun z hz => hz.1.add hz.2

theorem Jet.neg (h : Jet n f) : Jet n (-f) := by
  induction n generalizing f with
  | zero => exact h.bound.neg
  | succ n ih =>
    obtain ⟨hf,F,hF,hF'⟩ := h
    exact ⟨hf.neg,-F,hF.mono fun _ h => h.neg,ih hF'⟩

theorem Jet.mul (h : Jet n f) (k : Jet n g) : Jet n (f*g) := by
  induction n generalizing f g with
  | zero => exact h.bound.mul k.bound
  | succ n ih =>
    have ha := h.lower
    have hb := k.lower
    obtain ⟨hf,F,hF,hF'⟩ := h
    obtain ⟨hg,G,hG,hG'⟩ := k
    refine ⟨hf.mul hg,F*g+f*G,?_,(ih hF' hb).add (ih ha hG')⟩
    exact (hF.and hG).mono fun z hz => hz.1.mul hz.2

theorem Jet.sincos (h : Jet n f) :
    Jet n (fun p r => sin (f p r)) ∧ Jet n (fun p r => cos (f p r)) := by
  have hs : PolyBound (fun p r => sin (f p r)) :=
    .of_bound (A := 1) (Eventually.of_forall fun _ => abs_sin_le_one _)
  have hc : PolyBound (fun p r => cos (f p r)) :=
    .of_bound (A := 1) (Eventually.of_forall fun _ => abs_cos_le_one _)
  induction n with
  | zero => exact ⟨hs,hc⟩
  | succ n ih =>
    obtain ⟨isn,ic⟩ := ih h.lower
    obtain ⟨_,F,hF,hF'⟩ := h
    exact ⟨⟨hs,_,hF.mono (fun _ h => h.sin),ic.mul hF'⟩,
      ⟨hc,_,hF.mono (fun _ h => h.cos),isn.neg.mul hF'⟩⟩

theorem Jet.exp (h : Jet n f) (hb : ∀ᶠ z in regime, f z.1 z.2 ≤ 1) :
    Jet n (fun p r => Real.exp (f p r)) := by
  have he : PolyBound (fun p r => Real.exp (f p r)) := by
    apply PolyBound.of_bound (A := Real.exp 1)
    filter_upwards [hb] with z hz
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hz
  induction n with
  | zero => exact he
  | succ n ih =>
    have hi := ih h.lower
    obtain ⟨_,F,hF,hF'⟩ := h
    exact ⟨he,_,hF.mono (fun _ h => h.exp),hi.mul hF'⟩

theorem Jet.inv (h : Jet n f) (hb : ∀ᶠ z in regime, 1/2 ≤ f z.1 z.2) :
    Jet n f⁻¹ := by
  have he : PolyBound f⁻¹ := by
    apply PolyBound.of_bound (A := 2)
    filter_upwards [hb] with z hz
    simp only [Pi.inv_apply,abs_of_pos (inv_pos.mpr (by linarith : 0 < f z.1 z.2))]
    rw [← one_div,div_le_iff₀ (by linarith : 0 < f z.1 z.2)]
    linarith
  induction n with
  | zero => exact he
  | succ n ih =>
    have hi := ih h.lower
    obtain ⟨_,F,hF,hF'⟩ := h
    refine ⟨he,(-F)*(f⁻¹*f⁻¹),?_,hF'.neg.mul (hi.mul hi)⟩
    filter_upwards [hF,hb] with z hd hz
    simpa only [Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,div_eq_mul_inv,pow_two,mul_inv_rev] using
      hd.inv (by linarith : f z.1 z.2 ≠ 0)

theorem Tame.sum (h : Tame f) (k : Tame g) : Tame (f+g) := fun n => (h n).add (k n)
theorem Tame.prod (h : Tame f) (k : Tame g) : Tame (f*g) := fun n => (h n).mul (k n)
theorem Tame.neg (h : Tame f) : Tame (-f) := fun n => (h n).neg
theorem Tame.sub (h : Tame f) (k : Tame g) : Tame (f-g) := by
  rw [sub_eq_add_neg]; exact h.sum k.neg

theorem frozen {u : Input → ℝ} (h : PolyBound (fun p _ => u p)) :
    Tame (fun p _ => u p) := by
  intro n
  induction n generalizing u with
  | zero => exact h
  | succ n ih =>
    exact ⟨h,fun _ _ => 0,Eventually.of_forall (fun z => hasDerivAt_const _ _),
      ih (u := fun _ => 0) (PolyBound.const _)⟩

theorem tame_const (c : ℝ) : Tame (fun _ _ => c) :=
  frozen (u := fun _ => c) (PolyBound.const c)

theorem tame_eps : Tame eps := by
  intro n
  cases n with
  | zero => exact epsilon_bound
  | succ n => exact ⟨epsilon_bound,_,Eventually.of_forall (fun z => hasDerivAt_id' _),
      tame_const 1 n⟩

theorem Tame.pow (h : Tame f) (m : ℕ) : Tame (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact tame_const 1
  | succ m ih => rw [pow_succ]; exact ih.prod h

end Stability.Pulses.Word
