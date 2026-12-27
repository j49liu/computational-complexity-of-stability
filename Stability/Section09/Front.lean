import Stability.Section09.TestForm
import Stability.Section09.Clear
import Stability.Section09.CapExtract

/-! # The equations at the zero parameter and on the equator -/
noncomputable section
namespace Stability.Reward
open Filter Topology Rates.Universal
namespace Tests.Data
variable {N H : ℕ} (D : Data N H)

def drive (e a : ℝ) (x : Vec (Extra N)) :=
  D.dynamics e 1 x - D.dynamics e 0 x + a • D.dynamics e 0 x

theorem drive_eq (e : ℝ) {a : ℝ} (ha : 0 < a) (x : Vec (Extra N)) :
    D.drive e a x = a • D.dynamics e a⁻¹ x := by
  funext i
  rcases i with i|i
  · simp only [drive,dynamics,cat,Sum.elim_inl,field,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · fin_cases i <;>
      simp [drive,dynamics,cat,Select.field,Select.triple,Select.rotating,ha.ne']

def baseInput (v : Cap (Option (Extra N))) :=
  D.drive (v none) (body v none) (body (body v))

def accInput (v : Cap (Extra N)) := D.output (v none) (body v)

def Ready (m : ℕ) :=
  1 ≤ m ∧ VClear D.baseInput (2*m) ∧ VClear D.accInput (2*m)

theorem ready : ∃ m, D.Ready m := by
  have h : VForm D.baseInput := by
    have h₀ := D.dynamic_form (Form.var none) Form.zero
      (VForm.id (ι := Option (Option (Extra N)))).drop.drop
    have h₁ := D.dynamic_form (Form.var none) Form.one
      (VForm.id (ι := Option (Option (Extra N)))).drop.drop
    exact (h₁.sub h₀).add (VForm.scale (Form.var (some none)) h₀)
  have k : VForm D.accInput := D.output_form (Form.var none) VForm.id.drop
  obtain ⟨m,hm,h',k'⟩ := ((eventually_ge_atTop 1).and (h.clear.and k.clear)).exists
  exact ⟨m,hm,h'.raise (by omega),k'.raise (by omega)⟩

def front (m : ℕ) (e a : ℝ) (Y : Cap (Extra N)) :=
  Y none ^ (2*m) • D.drive e a (affine Y)

def drift (m : ℕ) (k a b : ℝ) (Y : Cap (Extra N)) :=
  (k * speed a m Y) • D.output b (affine Y)

theorem front_eq (m : ℕ) (e : ℝ) {a : ℝ} (ha : 0 < a) (Y : Cap (Extra N)) :
    D.front m e a Y = speed a m Y • D.dynamics e a⁻¹ (affine Y) := by
  rw [front,D.drive_eq e ha,smul_smul,speed,pow_mul,mul_comm]

variable {ι : Type} {e k a b : Vec ι → ℝ} {Y : Vec ι → Cap (Extra N)} {m : ℕ}

theorem front_form (hr : D.Ready m) (he : Form e) (ha : Form a) (hY : VForm Y) :
    VForm (fun v => D.front m (e v) (a v) (Y v)) :=
  hr.2.1.use (y := fun v => cap (e v) (cap (a v) (affine (Y v)))) (hY none)
    (clear_cap (hY none) he (clear_cap (hY none) ha (clear_ratio (hY none) hY.drop)))

theorem drift_form (hr : D.Ready m) (hk : Form k) (ha : Form a) (hb : Form b)
    (hY : VForm Y) : VForm (fun v => D.drift m (k v) (a v) (b v) (Y v)) := by
  have h := hr.2.2.use (y := fun v => cap (b v) (affine (Y v))) (hY none)
    (clear_cap (hY none) hb (clear_ratio (hY none) hY.drop))
  have hd := VForm.scale (hk.mul ha) h
  simp only [smul_smul,mul_assoc,pow_mul] at hd
  exact hd

end Tests.Data
end Stability.Reward
