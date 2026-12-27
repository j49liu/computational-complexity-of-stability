import Stability.Section03.LSWords
import Stability.Section03.LSLie

/-! Explicit operations for Lemma 3.3. We generate the two nonlinear
angular fields later by Lie brackets, so there are only seven kinds of
elementary flow. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology ContDiff Set Stability.Pulses.Lie Real

inductive Kind where
  | rad | lin | quad | sin | cos | rot | shear
  deriving DecidableEq

def Kind.field (k : Kind) (z : State) : State :=
  match k with
  | .rad => (1,0)
  | .lin => (z.1,0)
  | .quad => (z.1^2,0)
  | .sin => (Real.sin z.2,0)
  | .cos => (Real.cos z.2,0)
  | .rot => (0,1)
  | .shear => (0,z.1)

def Kind.atTime (k : Kind) (s : ℝ) (z : State) : State :=
  match k with
  | .rad => (z.1+s,z.2)
  | .lin => (z.1*exp s,z.2)
  | .quad => (z.1/(1-s*z.1),z.2)
  | .sin => (z.1+s*Real.sin z.2,z.2)
  | .cos => (z.1+s*Real.cos z.2,z.2)
  | .rot => (z.1,z.2+s)
  | .shear => (z.1,z.2+s*z.1)

variable (k : Kind)
@[simp] theorem Kind.start (z : State) : k.atTime 0 z = z := by
  cases k <;> simp [atTime]

theorem Kind.inverse {s : ℝ} {z : State} (h : k = .quad → 1-s*z.1 ≠ 0) :
    k.atTime (-s) (k.atTime s z) = z := by
  cases k <;> simp [atTime,Real.exp_neg]
  have h₀ := h rfl
  have he : 1 + s * (z.1/(1-s*z.1)) = 1/(1-s*z.1) := by field_simp; ring
  rw [he, div_div_div_cancel_right₀ h₀,div_one]

theorem Kind.solve {s : ℝ} {z : State} (h : k = .quad → 1-s*z.1 ≠ 0) :
    HasDerivAt (fun u => k.atTime u z) (k.field (k.atTime s z)) s := by
  have hi := hasDerivAt_id' s
  have hc := hasDerivAt_const s z.2
  have hx := hasDerivAt_const s z.1
  cases k
  · exact (hi.const_add _).prodMk hc
  · simpa [atTime,field] using (hi.exp.const_mul z.1).prodMk hc
  · have hd := (hx.div ((hi.mul_const z.1).const_sub 1) (h rfl)).prodMk hc
    simpa only [atTime,field,Pi.div_apply,one_mul,zero_mul,zero_sub,neg_neg,mul_neg,pow_two,div_mul_div_comm] using hd
  · simpa [atTime,field] using ((hi.mul_const (Real.sin z.2)).const_add z.1).prodMk hc
  · simpa [atTime,field] using ((hi.mul_const (Real.cos z.2)).const_add z.1).prodMk hc
  · exact hx.prodMk (hi.const_add _)
  · simpa [atTime,field] using hx.prodMk ((hi.mul_const z.1).const_add z.2)

theorem Kind.scaled {b t : ℝ} {z : State} (h : k = .quad → 1-t*b*z.1 ≠ 0) :
    HasDerivAt (fun s => k.atTime (s*b) z)
      (b • k.field (k.atTime (t*b) z)) t := by
  simpa only [one_mul, Function.comp_def] using (k.solve h).scomp t ((hasDerivAt_id' t).mul_const b)

def move (b : ℝ) (n : ℕ) : Map := fun z => k.atTime (c * (b*z.1^n)) z.2

theorem smooth_move (b : ℝ) {n : ℕ} (hn : k = .quad → 0 < n) :
    Smooth (move k b n) := by
  intro z
  cases k
  case quad =>
    have h₀ : 1 - c * (b * (0:ℝ)^n) * z.1 ≠ 0 := by simp [zero_pow (hn rfl).ne']
    unfold move Kind.atTime
    exact (contDiffAt_snd.fst.div (by fun_prop) h₀).prodMk contDiffAt_snd.snd
  all_goals unfold move Kind.atTime; fun_prop

theorem back_move (b : ℝ) {n : ℕ} (hn : k = .quad → 0 < n) :
    Back (move k b n) (move k (-b) n) := by
  intro x
  have h : ∀ᶠ z : Arg in 𝓝 (0,x), k = .quad → 1-c*(b*z.1^n)*z.2.1 ≠ 0 := by
    by_cases hk : k = .quad
    · have hc : Continuous (fun z : Arg => 1-c*(b*z.1^n)*z.2.1) := by fun_prop
      have h₀ : 1-c*(b*(0:ℝ)^n)*x.1 ≠ 0 := by simp [zero_pow (hn hk).ne']
      exact ((hc.continuousAt (x := (0,x))).eventually_ne h₀).mono (fun _ h _ => h)
    exact Eventually.of_forall fun _ he => (hk he).elim
  filter_upwards [h] with z hz
  simpa only [chain,move,neg_mul,mul_neg] using k.inverse hz

def elementary (b : ℝ) (n : ℕ) (hn : k = .quad → 0 < n) : Germ :=
  ⟨_,_,smooth_move k b hn,smooth_move k (-b) hn,back_move k b hn,by
    simpa only [neg_neg] using back_move k (-b) hn⟩

theorem atom_lead (b : ℝ) :
    Lead (elementary k b 1 (by simp)) 1 (fun x => (c*b) • k.field x) := by
  refine ⟨Nat.one_pos,fun x => by simp [elementary,move],fun x => ?_⟩
  have hh := k.scaled (b := c*b) (t := 0) (z := x) (by simp)
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hh
  simpa [elementary,move,mul_assoc,mul_left_comm,mul_comm] using h


