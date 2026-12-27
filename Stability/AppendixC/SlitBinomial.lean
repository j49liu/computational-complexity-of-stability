import Stability.AppendixC.SlitScalar

/-! # Taylor coefficients for the composition F((x + iy)²)

A query of total planar degree 2m requires only the rational coefficient
of degree m. The sum of the absolute binomial weights in this block is
at most (2R)^(2m) on the radius R box. The factorial bound on the
original coefficients thus gives a computable bound on both components.
-/
noncomputable section
namespace Stability.Slit
open Plane Pad Power Scalar.Numeric Complex
open Resonance.Compiler (direction direction_pr direction_spec)

namespace Binomial

abbrev Slots := Σ m : ℕ, Fin (2*m+1)

def place (s : Slots) : Multi 3 := ((s.2.val,2*s.1-s.2.val),0)

theorem injective : Function.Injective place := by
  rintro ⟨m,i⟩ ⟨n,j⟩ h
  simp only [place,Prod.mk.injEq] at h
  have he : m = n := by omega
  subst m
  rw [show i = j from Fin.ext h.1.1]

def order (r : Multi 3) := r.1.1+r.1.2

def Active (r : Multi 3) : Prop := order r % 2 = 0 ∧ r.2 0 = 0 ∧ r.2 1 = 0 ∧ r.2 2 = 0

instance (r : Multi 3) : Decidable (Active r) := by unfold Active; infer_instance

theorem range_of_active {r : Multi 3} (h : Active r) : r ∈ Set.range place := by
  obtain ⟨hm,h₀,h₁,h₂⟩ := h
  unfold order at hm
  refine ⟨⟨order r/2,⟨r.1.1,by unfold order; omega⟩⟩,?_⟩
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · simp only [place,order]
    omega
  funext i
  fin_cases i <;> simp [place,h₀,h₁,h₂]

theorem degree_place (m : ℕ) (i : Fin (2*m+1)) : degree (place ⟨m,i⟩) = 2*m := by
  simp [degree,place]
  omega

theorem order_pr : Primrec order :=
  Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)

theorem active_pr : PrimrecPred Active :=
  (Primrec.eq.comp (Primrec.nat_mod.comp order_pr (.const 2)) (.const 0)).and
    ((Primrec.eq.comp (Five.Program.pos_pr 0) (.const 0)).and
      ((Primrec.eq.comp (Five.Program.pos_pr 1) (.const 0)).and
        (Primrec.eq.comp (Five.Program.pos_pr 2) (.const 0))))

def multiplier (u : ℕ → QCode) (r : Multi 3) :=
  if Active r then mulQ (natQ ((order r).choose r.1.1)) (u r.1.2) else natQ 0

theorem multiplier_pr {u : ℕ → QCode} (hu : Primrec u) : Primrec (multiplier u) :=
  Primrec.ite active_pr (mulQ_pr.comp
    (natQ_pr.comp (Jet.choose.comp order_pr (Primrec.fst.comp .fst)))
    (hu.comp (Primrec.snd.comp .fst))) (.const _)

def code (c : ℕ → ℕ → QCode) (u : ℕ → QCode) (e : ℕ) (r : Multi 3) :=
  mulQ (c e (order r/2)) (multiplier u r)

theorem code_comp {c : ℕ → ℕ → QCode} {u : ℕ → QCode} (hc : Computable₂ c)
    (hu : Primrec u) : Computable₂ (code c u) :=
  (mulQ_pr.to_comp.comp
    (hc.comp .fst ((Primrec.nat_div.comp order_pr (.const 2)).to_comp.comp .snd))
    ((multiplier_pr hu).to_comp.comp .snd)).to₂

variable (ψ : ℂ →L[ℝ] ℝ)

def factor (a : ℕ → ℚ) (r : Multi 3) : ℝ :=
  if Active r then (a (order r/2) : ℝ) * ((order r).choose r.1.1 * ψ (I^r.1.2)) else 0

theorem code_val {c : ℕ → ℕ → QCode} {a : ℕ → ℕ → ℚ} {u : ℕ → QCode}
    (hv : ∀ e m, val (c e m) = (a e m : ℝ)) (hu : ∀ j, val (u j) = ψ (I^j))
    (e : ℕ) (r : Multi 3) : val (code c u e r) = factor ψ (a e) r := by
  by_cases h : Active r <;> simp [code,multiplier,factor,h,hu,hv]

theorem off_range (a : ℕ → ℚ) {r : Multi 3} (h : r ∉ Set.range place) :
    factor ψ a r = 0 := by
  simp [factor,mt range_of_active h]

theorem factor_place (a : ℕ → ℚ) (m : ℕ) (i : Fin (2*m+1)) :
    factor ψ a (place ⟨m,i⟩) = (a m : ℝ) * ((2*m).choose i * ψ (I^(2*m-i.val))) := by
  have hi : i.val+(2*m-i.val) = 2*m := by omega
  simp [factor,Active,place,order,hi]

def major (R : ℕ) (s : Slots) : ℝ :=
  ((2*s.1).choose s.2 * (R:ℝ)^(2*s.1)) / s.1.factorial

theorem major_nonneg (R : ℕ) (s : Slots) : 0 ≤ major R s := by unfold major; positivity

theorem major_row (R m : ℕ) :
    HasSum (fun i : Fin (2*m+1) => major R ⟨m,i⟩) (((2*(R:ℝ))^2)^m / m.factorial) := by
  rw [← pow_mul]
  exact (Five.Program.choose_hasSum (2*m) R).div_const _

theorem major_sum (R : ℕ) : HasSum (major R) (Real.exp ((2*(R:ℝ))^2)) := by
  have hs := ExpList.series ((2*(R:ℝ))^2)
  apply hs.sigma_of_hasSum (major_row R)
  apply (summable_sigma_of_nonneg (major_nonneg R)).mpr
  exact ⟨fun m => (major_row R m).summable,hs.summable.congr fun m => (major_row R m).tsum_eq.symm⟩

def bound (R : ℕ) := 3^((2*R)^2)

theorem bound_pr : Primrec bound :=
  Five.Program.power_pr.comp (.const 3)
    (Five.Program.power_pr.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 2))

theorem major_le (R : ℕ) : Real.exp ((2*(R:ℝ))^2) ≤ bound R := by
  rw [show (2*(R:ℝ))^2 = (((2*R)^2:ℕ):ℝ)*1 by push_cast; ring,Real.exp_nat_mul,bound]
  push_cast
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le) _

variable {a : ℕ → ℚ} (hb : ∀ m, |a m| ≤ Interpolation.cap m) (hψ : ∀ z, |ψ z| ≤ ‖z‖)

include hb hψ

theorem dominates (R : ℕ) (s : Slots) :
    (R:ℝ)^degree (place s) * |factor ψ a (place s)| ≤ major R s := by
  obtain ⟨m,i⟩ := s
  have hc : |(a m : ℝ)| ≤ 1 / m.factorial := by
    have h : |(a m : ℝ)| ≤ 1 / (3 * m.factorial) := by
      simpa [Interpolation.cap] using (Rat.cast_le (K := ℝ)).mpr (hb m)
    exact h.trans (one_div_le_one_div_of_le (by positivity) (by
      linarith [Nat.cast_nonneg (α := ℝ) m.factorial]))
  have hu : |ψ (I^(2*m-i.val))| ≤ 1 := by simpa using hψ (I^(2*m-i.val))
  rw [degree_place,factor_place,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((2*m).choose i))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hc
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  simp only [major]
  ring

theorem weighted (R : ℕ) :
    Summable (fun r => (R:ℝ)^degree r * |factor ψ a r|) ∧
    (∑' r, (R:ℝ)^degree r * |factor ψ a r|) ≤ bound R := by
  let f := fun r => (R:ℝ)^degree r * |factor ψ a r|
  have hc : Summable (f ∘ place) := Summable.of_nonneg_of_le
    (fun _ => by unfold Function.comp f; positivity) (dominates ψ hb hψ R) (major_sum R).summable
  have hs : HasSum f (∑' s, f (place s)) :=
    (injective.hasSum_iff (by intro r hr; simp [f,off_range ψ a hr])).mp hc.hasSum
  exact ⟨hs.summable,hs.tsum_eq.trans_le
    (hasSum_le (dominates ψ hb hψ R) hc.hasSum (major_sum R) |>.trans (major_le R))⟩

theorem summable (x : Space 3) :
    Summable (fun r => monomial x r * factor ψ a r) := by
  obtain ⟨R,hR⟩ := exists_nat_gt ‖x‖
  apply Summable.of_norm_bounded (weighted ψ hb hψ R).1
  intro r
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mono r hR.le) (abs_nonneg _)

omit hb hψ

def z (x : Space 3) : ℂ := x.1 0 + I * x.1 1

theorem block (x : Space 3) (m : ℕ) :
    HasSum (fun i : Fin (2*m+1) => monomial x (place ⟨m,i⟩) * factor ψ a (place ⟨m,i⟩))
      (ψ ((a m : ℂ) * (z x ^ 2)^m)) := by
  have hz : z x ^ (2*m) = ∑ i : Fin (2*m+1), Five.Program.bin (x.1 0) (x.1 1) I (2*m) i := by
    rw [Five.Program.bin_sum,z,mul_comm I]
  rw [← pow_mul,hz,Finset.mul_sum,map_sum]
  apply (hasSum_fintype _).congr_fun
  intro i
  rw [factor_place,Five.Program.bin]
  have he : (a m : ℂ) = ↑(a m : ℝ) := (Complex.ofReal_ratCast _).symm
  rw [he,← Complex.real_smul,← Complex.real_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp [monomial,place]
  ring

theorem expansion {F : ℂ → ℂ} (hb : ∀ m, |a m| ≤ Interpolation.cap m)
    (hψ : ∀ u, |ψ u| ≤ ‖u‖) (hs : ∀ u, HasSum (fun m => (a m : ℂ) * u^m) (F u))
    (x : Space 3) : HasSum (fun r => monomial x r * factor ψ a r) (ψ (F ((z x)^2))) := by
  apply (injective.hasSum_iff ?_).mp
  · exact ((hs ((z x)^2)).mapL ψ).sigma_of_hasSum (block ψ x)
      ((summable ψ hb hψ x).comp_injective injective)
  intro r hr
  simp [off_range ψ a hr]

theorem named {F : ℕ → ℂ → ℂ} {a : ℕ → ℕ → ℚ} {c : ℕ → ℕ → QCode}
    (hc : Computable₂ c) (hv : ∀ e m, val (c e m) = (a e m : ℝ))
    (hb : ∀ e m, |a e m| ≤ Interpolation.cap m)
    (hs : ∀ e w, HasSum (fun m => (a e m : ℂ) * w^m) (F e w))
    {u : ℕ → QCode} (hu : Primrec u) (hv' : ∀ j, val (u j) = ψ (I^j))
    (hψ : ∀ w, |ψ w| ≤ ‖w‖) :
    Named (fun e (x : Space 3) => ψ (F e ((z x)^2))) := by
  refine ⟨code c u,bound,code_comp hc hu,bound_pr.to_comp,?_,?_⟩
  · intro e x
    simp only [code_val ψ hv hv']
    exact expansion ψ (hb e) hψ (hs e) x
  intro e R s
  simp only [code_val ψ hv hv']
  obtain ⟨he,hM⟩ := weighted ψ (hb e) hψ R
  exact (he.sum_le_tsum s (fun _ _ => by positivity)).trans hM

end Binomial

theorem binomial {F : ℕ → ℂ → ℂ} {a : ℕ → ℕ → ℚ} {c : ℕ → ℕ → QCode}
    (hc : Computable₂ c) (hv : ∀ e m, val (c e m) = (a e m : ℝ))
    (hb : ∀ e m, |a e m| ≤ Interpolation.cap m)
    (hs : ∀ e z, HasSum (fun m => (a e m : ℂ) * z^m) (F e z)) :
    NamedC (fun e (x : Space 3) => F e ((x.1 0 + Complex.I * x.1 1)^2)) :=
  ⟨Binomial.named reCLM hc hv hb hs (Primrec.fst.comp direction_pr)
    (fun j => (direction_spec j).1) abs_re_le_norm,
   Binomial.named imCLM hc hv hb hs (Primrec.snd.comp direction_pr)
    (fun j => (direction_spec j).2) abs_im_le_norm⟩

end Stability.Slit
