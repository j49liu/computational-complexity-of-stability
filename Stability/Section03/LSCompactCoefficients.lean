import Stability.Section03.CodedArcs

/-! Bounds away from the high-frequency regime of Lemma 3.5.
Here R bounds the squared radius of the clock, and W bounds its reciprocal. -/
noncomputable section
namespace Stability.Pulses.Word
open Real Stability.Pulses.Lie Coordinate

variable {R W : ℝ}

theorem Legal.bounded {f : Factor} (h : Legal f) (e : ℕ) (hR : 0 ≤ R) (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : Time, (t:ℝ)⁻¹ ≤ R → (t:ℝ) ≤ W → |f e t| ≤ K := by
  induction h with
  | neg _ ih =>
    obtain ⟨K,hK,h⟩ := ih
    exact ⟨K,hK,fun t hr hw => by simpa using h t hr hw⟩
  | mul _ _ ih jh =>
    obtain ⟨K,hK,h⟩ := ih
    obtain ⟨B,hB,g⟩ := jh
    refine ⟨K*B,mul_nonneg hK hB,fun t hr hw => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (h t hr hw) (g t hr hw) (abs_nonneg _) hK
  | base h =>
    cases h with
    | rat a => exact ⟨_,abs_nonneg (a:ℝ),fun _ _ _ => le_rfl⟩
    | param => exact ⟨_,abs_nonneg (e:ℝ),fun _ _ _ => le_rfl⟩
    | pow n =>
      refine ⟨W^n,by positivity,fun t hr hw => ?_⟩
      rw [abs_of_pos (pow_pos t.property _)]
      exact pow_le_pow_left₀ t.property.le hw _
    | inv n =>
      refine ⟨R^n,by positivity,fun t hr hw => ?_⟩
      rw [abs_of_pos (inv_pos.mpr (pow_pos t.property _)),← inv_pow]
      exact pow_le_pow_left₀ (inv_pos.mpr t.property).le hr _

theorem Letter.speed_bound (l : Letter) (e H : ℕ) (hR : 0 ≤ R) (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : Time, (t:ℝ)⁻¹ ≤ R → (t:ℝ) ≤ W →
      |l.speed e t ((t:ℝ)^H)⁻¹| ≤ K := by
  obtain ⟨K,hK,h⟩ := l.legal.bounded e hR hW
  refine ⟨K * (R^H)^l.n,by positivity,fun t hr hw => ?_⟩
  have ht := t.property
  rw [speed,abs_mul,abs_of_pos (by positivity : 0 < ((t.val^H)⁻¹)^l.n),← inv_pow]
  exact mul_le_mul (h t hr hw) (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hr H) l.n) (by positivity) hK

theorem kernel_bound {T : ℝ} (ht : 0 < T) (hw : T ≤ W) (N : ℕ) (α θ : ℝ) :
    kernel T N α θ ≤ 1 + 2*W^N := by
  let r := rho T N
  obtain ⟨hp,hu⟩ := rho_mem (N := N) ht
  have hx : 0 < 1-r := sub_pos.mpr hu
  have hz : (1-r)^2 ≤ 1-2*r*cos (θ-α)+r^2 := by
    nlinarith [mul_le_of_le_one_right (show 0 ≤ r from hp.le) (cos_le_one (θ-α))]
  calc
    _ ≤ (1-r^2)/(1-r)^2 := div_le_div_of_nonneg_left
      (by change 0 ≤ 1-(rho T N)^2; nlinarith) (by positivity) hz
    _ = 1+2*T^N := by
      have he : (1-r)*(1+T^N) = 1 := by unfold r rho; field_simp; ring
      rw [div_eq_iff (by positivity)]
      nlinarith [congrArg (fun z => z*r) he]
    _ ≤ _ := by gcongr

theorem Kind.sq_bound (k : Kind) (x : State) (hx : 1 ≤ x.1) :
    |(k.field x).1| ≤ x.1^2 := by
  have h : 1 ≤ x.1^2 := one_le_pow₀ hx
  cases k <;> simp only [Kind.field,abs_one,abs_zero,abs_of_nonneg (sq_nonneg x.1)]
  · exact h
  · rw [abs_of_pos (by linarith : 0 < x.1)]; nlinarith
  · exact le_rfl
  · exact (abs_sin_le_one _).trans h
  · exact (abs_cos_le_one _).trans h
  all_goals positivity

theorem angular_bound (w : List Letter) (H N e : ℕ) (hR : 0 ≤ R) (hW : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : Chart, r.e = e → (r.t:ℝ)⁻¹ ≤ R → (r.t:ℝ) ≤ W →
      1 ≤ r.x.1 → |(angular w H N r).1| ≤ K*r.x.1^2 := by
  choose b hb hs using fun i : Fin w.length => (w.get i).speed_bound e H hR hW
  refine ⟨∑ i, (1+2*W^N)*b i,Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (hb i),fun r he hr hw hx => ?_⟩
  simp only [angular,driven,Prod.fst_add,zero_add,Prod.fst_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change |kernel r.t N (center i) r.θ *
    ((w.get i).speed r.e r.t ((r.t:ℝ)^H)⁻¹ * ((w.get i).k.field r.x).1)| ≤ _
  rw [abs_mul,abs_mul,he,abs_of_pos (kernel_pos r.t.property),mul_assoc]
  exact mul_le_mul (kernel_bound r.t.property hw _ _ _)
    (mul_le_mul (hs i _ hr hw) ((w.get i).k.sq_bound _ hx) (abs_nonneg _) (hb i))
    (by positivity) (by positivity)

theorem chi_bound (r : Chart) (ℓ : ℕ) (hr : (r.t:ℝ)⁻¹ ≤ R) :
    |chi ℓ r.pt| ≤ (1+√R)^ℓ := by
  rw [← r.time] at hr
  have h : |r.pt z₁| ≤ √R := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right
    (sq_nonneg (r.pt z₂))).trans hr |>.trans_eq' (sq_abs _).symm)
  rw [chi,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_add_le _ _).trans (by rw [abs_one]; gcongr)

end Stability.Pulses.Word
