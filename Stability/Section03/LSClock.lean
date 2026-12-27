import Stability.Section03.LSTrajectory

/-! Short segments and complete turns of a single uniform pulse family.
The clock, the sizes of the two error exponents, and the word are chosen
before the input index. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows

def idle : Letter :=
  ⟨.rot,_,.base (.rat 0),0,(fun h => by cases h),fun _ => Or.inl rfl⟩

theorem add_idle (w : List Letter) (e : ℕ) (t : Time) :
    eval (idle::w) e t = eval w e t := by
  have ho : idle.op e t = empty := by
    apply Germ.ext <;> funext z <;>
      simp [idle,Letter.op,elementary,move,Kind.atTime,empty]
  rw [eval,ho]
  rfl

theorem eventual_drift (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, drift n T < 1 := by
  filter_upwards [eventually_ge_atTop ((1+(n:ℝ))*c+2)] with T ht
  have hc := c_pos
  have hp : 0 < T := by linarith [mul_pos (by positivity : 0 < 1+(n:ℝ)) hc]
  rw [drift,div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),one_mul]
  nlinarith [sq_nonneg (T-1)]

def Accurate (w : List Letter) (H N J b : ℕ) (U : Family) (e : ℕ) (t : Time) :=
  ∀ x v d, Trajectory w e H N t x v d 0 c → |(x 0).1| + 2 ≤ (t:ℝ) →
    ‖x c - x 0 - ((t:ℝ)^(H*b))⁻¹ • U e t (x 0)‖ ≤ ((t:ℝ)^(H*b+J))⁻¹

theorem approximation {w : List Letter} {U : Family} {b : ℕ}
    (h : ∀ e t, Lead (eval w e t) b (U e t)) (hw : 0 < w.length) (J : ℕ) :
    ∃ H N K L : ℕ, 0 < H ∧ 2 ≤ N ∧ ∀ᶠ T : ℝ in atTop,
      ∀ ht : 0 < T, ∀ e : ℕ, (e:ℝ) ≤ T →
        Conditions w e H N K L ⟨T,ht⟩ ∧ Accurate w H N J b U e ⟨T,ht⟩ := by
  obtain ⟨A,hA,hslots⟩ := schedule w.length
  obtain ⟨K,L,R,hscale⟩ := scaled_bounds w
  obtain ⟨S,hS⟩ := choose_parameter h (J+1)
  let H := R+S+1
  obtain ⟨N,hN,hN'⟩ := choose_concentration w.length K L (H*b+(J+1)) A
  refine ⟨H,N,K,L,by unfold H; omega,hN,?_⟩
  filter_upwards [eventual_drift w.length,hN',
    eventually_ge_atTop ((R:ℝ)+S+2)] with T hdr ht' hT
  intro ht e he
  let t : Time := ⟨T,ht⟩
  have ht₂ : 2 ≤ T := by linarith
  have ht₁ : 1 ≤ T := by linarith
  have hc : Conditions w e H N K L t :=
    ⟨ht₁,hN,hdr,fun y hy => hscale H (by unfold H; omega) ⟨e,t,y⟩
      (by change (R:ℝ)+2 ≤ T; linarith) he hy⟩
  refine ⟨hc,fun x v d htraj hi => ?_⟩
  let p : Input := ⟨e,t,x 0⟩
  change |(x 0).1| + 2 ≤ T at hi
  have hm := htraj.compare hw hc hi hA (hslots T ht N)
    (ht'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ht₁)))
  have he₁ : ‖x c - result w p (small p H)‖ ≤ (T^(H*b+(J+1)))⁻¹ := hm.trans ht'
  have he₂ := (hS H (by unfold H; omega) p (by change (S:ℝ)+2 ≤ T; linarith)
    he (by change |(x 0).1| ≤ T; linarith)).2
  change ‖x c - p.x - (T^(H*b))⁻¹ • U e t p.x‖ ≤ (T^(H*b+J))⁻¹
  rw [show x c - p.x - (T^(H*b))⁻¹ • U e t p.x = (x c - result w p (small p H)) +
    (result w p (small p H) - p.x - (T^(H*b))⁻¹ • U e t p.x) by abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add he₁ he₂).trans
  change (T^(H*b+(J+1)))⁻¹ + (T^(H*b+(J+1)))⁻¹ ≤ (T^(H*b+J))⁻¹
  rw [← two_mul,← Nat.add_assoc,pow_succ,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ht₂ (by positivity)

/-- The angular return estimate and the bound on every short segment,
including segments crossing the clock origin. Both apply to arbitrary
solutions with the prescribed pointwise perturbation bound on the strip. -/
theorem clock {m : ℕ} (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D J : ℕ) :
    ∃ (w : List Letter) (H N b M : ℕ),
      0 < H ∧ 2 ≤ N ∧ 0 < b ∧ 0 < M ∧ ∀ᶠ T : ℝ in atTop,
      ∀ ht : 0 < T, ∀ e : ℕ, (e:ℝ) ≤ T →
        (∀ a b x v d, Trajectory w e H N ⟨T,ht⟩ x v d a b → a ≤ b → b ≤ a + c →
          |(x a).1| + 1 ≤ T → |(x b).1 - (x a).1| ≤ drift w.length T) ∧
        Accurate w H N (J+3) b (fun e t x => (c^M * test P a D e t x.1 x.2,0))
          e ⟨T,ht⟩ := by
  obtain ⟨w,b,M,hb,hM,h⟩ := synthesis P a D
  let U : Family := fun e t x => (c^M * test P a D e t x.1 x.2,0)
  have hu : ∀ e t, Lead (eval (idle::w) e t) b (U e t) := by
    intro e t
    rw [add_idle]
    exact h e t
  obtain ⟨H,N,K,L,hH,hN,hT⟩ := approximation hu (by simp) (J+3)
  refine ⟨idle::w,H,N,b,M,hH,hN,hb,hM,?_⟩
  filter_upwards [hT] with T h'
  intro ht e he
  obtain ⟨hc,ha⟩ := h' ht e he
  exact ⟨fun a b x v d htraj hab hl hi =>
    htraj.partial hc hi (right_mem_Icc.mpr hab) hl,ha⟩

end Stability.Pulses.Word
