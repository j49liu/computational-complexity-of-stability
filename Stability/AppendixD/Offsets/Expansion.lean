import Stability.AppendixD.Offsets.Laurent
import Stability.AppendixD.Offsets.Schedule

/-! Real Laurent amplitudes suffice for Gaussian coefficients.
An imaginary part shifts the corresponding phase by one quarter turn. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real Clock Entry Arithmetic

abbrev Signal := ℕ → ℝ → ℂ

inductive Expands : Signal → Prop
  | zero : Expands (fun _ _ => 0)
  | wave (a p : Entry) : Expands (fun e s => (a.f e s : ℂ)*character 1 (p.f e s))
  | add {F G : Signal} : Expands F → Expands G → Expands (fun e s => F e s + G e s)

theorem Expands.congr {F G : Signal} (h : Expands F)
    (he : ∀ e s, F e s = G e s) : Expands G :=
  (show F = G from funext fun e => funext (he e)) ▸ h

theorem phase_entry (P : Polynomial ℤ) :
    ∃ p : Entry, ∀ e s, p.f e s = P.eval₂ (Int.castRingHom ℝ) s⁻¹ := by
  induction P using Polynomial.induction_on' with
  | monomial n z =>
    exact ⟨constant z * reciprocal^n,by simp⟩
  | add P Q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by simp [ha,hb]⟩

theorem amplitude_power (n : ℤ) :
    ∃ a : Entry, ∀ e s, a.f e s = (s⁻¹)^n := by
  cases n with
  | ofNat n => exact ⟨reciprocal^n,by simp⟩
  | negSucc n => exact ⟨param^(n+1),by simp [zpow_negSucc]⟩

theorem term_expands (q : Term) :
    Expands (fun e s => q.eval e s⁻¹) := by
  obtain ⟨p,hp⟩ := phase_entry q.phase
  obtain ⟨a,ha⟩ := amplitude_power q.power
  let u := input^q.inputPower * a
  have h := (Expands.wave (constant q.re * u) p).add
    (Expands.wave (constant q.im * u) (p + constant (1/4)))
  apply h.congr
  intro e s
  simp only [mul_f,add_f,const_f,u,input_f,pow_f,hp,ha,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,character_quarter,Term.eval]
  unfold character osc
  simp only [one_mul,Complex.ofReal_mul,Complex.ofReal_ratCast,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_zpow]
  ring

theorem spectral_expands {F : ℕ → ℝ → ℝ} (hf : Spectral F) :
    ∃ H : Signal, Expands H ∧ ∀ e s, 0 < s → H e s = (F e s⁻¹:ℂ) := by
  obtain ⟨l,hl⟩ := hf
  refine ⟨fun e s => (l.map (fun q => q.eval e s⁻¹)).sum,?_,
    fun e s hs => (hl e _ (by positivity)).symm⟩
  clear hl
  induction l with
  | nil => simpa using Expands.zero
  | cons q l ih => simpa using (term_expands q).add ih

end Stability.Isolation.Offsets
