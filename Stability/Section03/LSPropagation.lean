import Stability.Section03.LSJets
import Stability.Section03.LSSynthesis

/-! Propagation of the polynomial derivative bounds through the actual
flow list. The initial angle is unrestricted. Only angular differences
and trigonometric functions of the angle need polynomial bounds. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real

abbrev Curve := Input → ℝ → State
def X (u : Curve) : Law := fun p r => (u p r).1
def Y (u : Curve) : Law := fun p r => (u p r).2 - p.x.2
def unitCurve : Curve := fun p _ => p.x

def StableJet (u : Curve) := Tame (X u) ∧ Tame (Y u)

theorem bounded_unit : StableJet unitCurve := by
  constructor
  · exact frozen (u := fun p => p.x.1) ⟨1,(occurs 0).mono fun z hz => by simpa using hz.2.2.1⟩
  · have he : Y unitCurve = (fun _ _ => 0) := by funext p r; simp [Y,unitCurve]
    rw [he]; exact tame_const 0

theorem Tame.bound {f : Law} (h : Tame f) : PolyBound f := h 0

theorem Tame.eq {f g : Law} (h : Tame f) (he : ∀ p r, f p r = g p r) :
    Tame g := (show f = g by funext p r; exact he p r) ▸ h

theorem StableJet.angle {u : Curve} (h : StableJet u) :
    Tame (fun p r => sin (u p r).2) ∧ Tame (fun p r => cos (u p r).2) := by
  have hs := frozen (u := fun p => sin p.x.2) (PolyBound.of_bound (A := 1)
    (Eventually.of_forall fun _ => abs_sin_le_one _))
  have hc := frozen (u := fun p => cos p.x.2) (PolyBound.of_bound (A := 1)
    (Eventually.of_forall fun _ => abs_cos_le_one _))
  have sa : Tame (fun p r => sin (Y u p r)) := fun n => ((h.2 n).sincos).1
  have ca : Tame (fun p r => cos (Y u p r)) := fun n => ((h.2 n).sincos).2
  exact ⟨((sa.prod hc).sum (ca.prod hs)).eq (by intros; simp [← sin_add,Y]),
    ((ca.prod hc).sub (sa.prod hs)).eq (by intros; simp [← cos_add,Y])⟩

def amp (l : Letter) : Law := fun p r => l.speed p.e p.t r

theorem amp_tame (l : Letter) : Tame (amp l) :=
  (frozen (u := fun p => l.α p.e p.t) l.legal.bound).prod (tame_eps.pow l.n)

theorem amp_small (l : Letter) (hn : 0 < l.n) {f : Law} (h : PolyBound f) (j : ℕ) :
    ∀ᶠ z in regime, |amp l z.1 z.2 * f z.1 z.2| < (z.1.T^j)⁻¹ := by
  have h₁ := l.legal.bound.mul (tame_eps.pow (l.n-1)).bound
  filter_upwards [(h₁.mul h).shrink j] with z hz
  have he : amp l z.1 z.2 * f z.1 z.2 =
      l.α z.1.e z.1.t * z.2^(l.n-1) * f z.1 z.2 * z.2 := by
    unfold amp Letter.speed
    conv => lhs; rw [← Nat.sub_add_cancel hn,pow_succ]
    ring
  rw [he]
  exact hz

def next (l : Letter) (u : Curve) : Curve :=
  fun p r => (l.op p.e p.t).run (r,u p r)

theorem safe_quad (l : Letter) (hk : l.k = .quad) {u : Curve} (h : StableJet u) :
    ∀ᶠ z in regime, c * |amp l z.1 z.2| * |X u z.1 z.2| < 1/2 := by
  filter_upwards [amp_small l (l.ok hk) ((PolyBound.const (2*c)).mul h.1.bound) 0]
    with z hz
  simp only [Pi.mul_apply,abs_mul,abs_of_pos (show 0 < 2*c by linarith [c_pos]),
    pow_zero,inv_one] at hz
  linarith

theorem StableJet.next (l : Letter) {u : Curve} (h : StableJet u) :
    StableJet (next l u) := by
  let v := (fun (_ : Input) (_ : ℝ) => c) * amp l
  have hv : Tame v := (tame_const c).prod (amp_tame l)
  have he (p : Input) (r : ℝ) : Word.next l u p r = l.k.atTime (v p r) (u p r) := rfl
  have hq := safe_quad l (u := u)
  rcases l with ⟨k,a,ha,n,hn,hfix⟩
  cases k
  case rad =>
    exact ⟨(h.1.sum hv).eq (fun p r => by simp [X,he,Kind.atTime]),h.2⟩
  case lin =>
    have hpos : 0 < n := by
      by_contra! h'; have := hfix (Nat.eq_zero_of_le_zero h'); simp at this
    have hb : ∀ᶠ z in regime, v z.1 z.2 ≤ 1 := by
      filter_upwards [amp_small ⟨.lin,a,ha,n,hn,hfix⟩ hpos (PolyBound.const c) 0] with z hz
      refine (le_abs_self _).trans ?_
      simpa [v,mul_comm] using hz.le
    have hex : Tame (fun p r => exp (v p r)) := fun m => (hv m).exp hb
    exact ⟨h.1.prod hex,h.2⟩
  case quad =>
    let den : Law := 1 - v * X u
    have hd : Tame den := (tame_const 1).sub (hv.prod h.1)
    have hb : ∀ᶠ z in regime, 1/2 ≤ den z.1 z.2 := by
      filter_upwards [hq rfl h] with z hz
      have hab : |v z.1 z.2 * X u z.1 z.2| < 1/2 := by
        simpa [v,abs_mul,abs_of_pos c_pos] using hz
      change 1/2 ≤ 1 - v z.1 z.2 * X u z.1 z.2
      linarith [le_abs_self (v z.1 z.2 * X u z.1 z.2)]
    have hi : Tame den⁻¹ := fun m => (hd m).inv hb
    refine ⟨(h.1.prod hi).eq ?_,h.2⟩
    intro p r
    simp [X,he,Kind.atTime,den,div_eq_mul_inv]
  case sin => exact ⟨h.1.sum (hv.prod h.angle.1),h.2⟩
  case cos => exact ⟨h.1.sum (hv.prod h.angle.2),h.2⟩
  case rot =>
    refine ⟨h.1,(h.2.sum hv).eq ?_⟩
    intro p r
    simp [Y,he,Kind.atTime]; ring
  case shear =>
    refine ⟨h.1,(h.2.sum (hv.prod h.1)).eq ?_⟩
    intro p r
    simp [Y,X,he,Kind.atTime]; ring

def trace (w : List Letter) (u : Curve) : Curve :=
  fun p r => (eval w p.e p.t).run (r,u p r)

theorem propagation (w : List Letter) (u : Curve) (hu : StableJet u) :
    StableJet (trace w u) ∧
    ∀ᶠ z in regime, Runs w z.1.e z.1.t z.2 (u z.1 z.2) (trace w u z.1 z.2) := by
  induction w generalizing u with
  | nil => exact ⟨hu,Eventually.of_forall (fun _ => rfl)⟩
  | cons l w ih =>
    obtain ⟨hv,hr⟩ := ih (next l u) (hu.next l)
    have hp : ∀ᶠ z in regime, l.k = .quad →
        c * |amp l z.1 z.2| * |X u z.1 z.2| < 1 := by
      by_cases hk : l.k = .quad
      · exact (safe_quad l hk hu).mono (fun _ h _ => by linarith)
      exact Eventually.of_forall fun _ h => (hk h).elim
    exact ⟨hv,(hp.and hr).mono fun z hz => run_cons l w _ _ _ _ _ hz.1 hz.2⟩

end Stability.Pulses.Word
