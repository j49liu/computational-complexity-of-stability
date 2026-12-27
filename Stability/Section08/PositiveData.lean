import Stability.Section08.Positive
import Stability.Section11.EndpointSearch

/-! # Fixed arity and a primitive recursive list of coefficients

The polynomial before substitution is fixed. Its parameter variable
becomes the constant e and every other substitution is independent of
e. Induction on this polynomial gives a uniform degree bound and
a primitive recursive printer in the rational row format. -/

noncomputable section
namespace Stability.Uniform.Positive
open MvPolynomial Endpoint.Code Scalar Numeric

variable {k r : ℕ} {p q : ℕ → MvPolynomial (Fin k) ℤ}

structure Effective (p : ℕ → MvPolynomial (Fin k) ℤ) : Prop where
  degree : ∃ d : ℕ, ∀ e, (p e).totalDegree ≤ d
  printer : ∃ g : ℕ → Row k, Primrec g ∧ ∀ e, poly (g e) = MvPolynomial.map (Int.castRingHom ℚ) (p e)

theorem Effective.coefficients (hp : Effective p) :
    ∃ c : ℕ → (Fin k → ℕ) → QCode, Primrec₂ c ∧ ∀ e d,
      rat (c e d) = ((p e).coeff (Finsupp.equivFunOnFinite.symm d) : ℚ) := by
  obtain ⟨g, hg, he⟩ := hp.printer
  refine ⟨fun e d => atDegree (g e) d, ((atDegree_pr k).comp (hg.comp .fst) .snd).to₂,
    fun e d => ?_⟩
  rw [← coeff_spec, he, coeff_map]
  rfl

theorem Effective.fixed (Q : MvPolynomial (Fin k) ℤ) : Effective (fun _ => Q) := by
  obtain ⟨l, hl⟩ := onto (MvPolynomial.map (Int.castRingHom ℚ) Q)
  exact ⟨⟨Q.totalDegree, fun _ => le_rfl⟩, fun _ => l, .const _, fun _ => hl⟩

theorem Effective.parameter (k : ℕ) :
    Effective (fun e => C (e:ℤ) : ℕ → MvPolynomial (Fin k) ℤ) := by
  refine ⟨⟨0, fun e => (totalDegree_C _).le⟩, fun e => [(0, natQ e)],
    Primrec.list_cons.comp ((Primrec.const _).pair natQ_pr) (.const []), fun e => ?_⟩
  have h₀ : Finsupp.equivFunOnFinite.symm (0 : Fin k → ℕ) = 0 := by ext; rfl
  simp [term, h₀, rat, natQ]

theorem Effective.add (hp : Effective p) (hq : Effective q) : Effective (fun e => p e + q e) := by
  obtain ⟨⟨a,ha⟩, f,hf,he⟩ := hp
  obtain ⟨⟨b,hb⟩, g,hg,hh⟩ := hq
  refine ⟨⟨max a b, fun e => (totalDegree_add _ _).trans (max_le_max (ha e) (hb e))⟩,
    fun e => f e ++ g e, Primrec.list_append.comp hf hg, ?_⟩
  intro e
  rw [append, he, hh, map_add]

theorem Effective.mul (hp : Effective p) (hq : Effective q) : Effective (fun e => p e * q e) := by
  obtain ⟨⟨a,ha⟩, f,hf,he⟩ := hp
  obtain ⟨⟨b,hb⟩, g,hg,hh⟩ := hq
  refine ⟨⟨a+b, fun e => (totalDegree_mul _ _).trans (Nat.add_le_add (ha e) (hb e))⟩,
    fun e => times (f e) (g e), (times_pr k).comp hf hg, ?_⟩
  intro e
  rw [times_spec, he, hh, map_mul]

theorem family_effective (b : Axis r ≃ Fin k) (Q : MvPolynomial (Rows.Vars r) ℤ) :
    Effective (family b Q) := by
  unfold family
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [bind₁_C_right]; exact Effective.fixed _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, bind₁_X_right]
    refine hp.mul ?_
    rcases i with _ | _ | q
    · exact Effective.parameter _
    · exact Effective.fixed _
    exact Effective.fixed _

def formal (b : Axis r ≃ Fin k) : Rows.Vars r → MvPolynomial (Option (Fin k)) ℤ
  | none => X none
  | some none => X (some (b none))
  | some (some q) => X (some (b (some (q, true)))) - X (some (b (some (q, false))))

theorem template_eval (b : Axis r ≃ Fin k) (Q : MvPolynomial (Rows.Vars r) ℤ)
    (e : ℕ) (x : Fin k → ℝ) :
    aeval (fun a => Option.elim a (e : ℝ) x) (bind₁ (formal b) Q) = aeval x (family b Q e) := by
  unfold family
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    simp only [map_mul, bind₁_X_right, hp]
    rcases i with _ | _ | q <;> simp [formal, subst]

theorem polynomial :
    ∃ k D : ℕ, ∃ j : Fin k, ∃ P : ℕ → MvPolynomial (Fin k) ℤ,
      ∃ Q : MvPolynomial (Option (Fin k)) ℤ,
      1 ≤ D ∧ (∀ e, (P e).totalDegree ≤ D) ∧
      (∀ (e : ℕ) (x : Fin k → ℝ), aeval (fun a => Option.elim a (e : ℝ) x) Q =
        aeval x (P e)) ∧ Effective P ∧ Entries j P := by
  obtain ⟨r, _, Q, hq⟩ := OAI.SingleFold.main 3 (by decide) relation relation_re
  let b := Fintype.equivFin (Axis r)
  have hp := family_effective b (Rows.rowPoly Q)
  obtain ⟨d, hd⟩ := hp.degree
  exact ⟨_, d+1, b none, _, _, Nat.succ_pos d, fun e =>
    (hd e).trans (Nat.le_succ _), template_eval b _, hp, entries hq b⟩

end Stability.Uniform.Positive
