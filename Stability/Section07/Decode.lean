import Stability.Section07.InspectionHit

/-! From completed graph passages to the required first-hit readings.
The decoded labels need only obey the interpreter condition when
the sequence is infinite and its labels eventually stabilize. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)
variable {e : ℕ} {K : ℝ} (B : Frame e K) {φ : ℝ → ℝ}

def Walk (L : I.Sections B a) (v : ℝ → U) (σ φ : ℝ → ℝ) :=
  ∃ (j n : ℕ → ℕ),
    (∀ (i : ℕ) x y, Cut φ ((i+1:ℝ)*B.w) x → Cut φ ((i+2:ℝ)*B.w) y →
      I.Spans B L v σ (j i) (n i) x y) ∧
    ((∀ i : ℕ, ∃ x, Cut φ ((i+1:ℝ)*B.w) x) →
      ∀ j₀ n₀, (∀ᶠ i in atTop, j i = j₀ ∧ n i = n₀) → ¬ Rates.Universal.U j₀ n₀)

def Displays (L : I.Sections B a) := I.Walk B L O.v (I.elapsed O)

theorem later {i : ℕ} {x y : ℝ} (hz : φ 0 < B.w)
    (hx : Cut φ ((i+1:ℝ)*B.w) x) (hy : Cut φ ((i+2:ℝ)*B.w) y) :
    0 < x ∧ x ≤ y := by
  have ht := B.turn
  have hi : 0 ≤ (i:ℝ)*B.w := by positivity
  refine ⟨lt_of_le_of_ne hx.1 ?_,hx.2.2 _ hy.1 (by rw [hy.2.1]; linarith)⟩
  intro he
  rw [he] at hz
  linarith [hx.2.1]

theorem read {L : I.Sections B a} {z : ℝ} (ha : 0 < a)
    (hz : z < B.w) (hturn : O.Turn z φ) (hp : ∀ t, 0 ≤ t → 0 < I.first a (O.v t))
    (hup : ∀ j : ℕ, ∀ t, 0 < t → φ t = j * B.w → 0 < P.gain a (O.v t) (O.s t))
    (hd : I.Displays O B L φ) : O.Read B φ := by
  classical
  obtain ⟨j,n,h,hd⟩ := hd
  have hz' : φ 0 < B.w := hturn.1.trans_lt hz
  have pass (i : ℕ) : ∃ t, ∀ x y, Cut φ ((i+1:ℝ)*B.w) x → Cut φ ((i+2:ℝ)*B.w) y →
      j i = e ∧ x ≤ t ∧ t ≤ y ∧ (i+1:ℝ)*B.w ≤ φ t ∧ B.Reading (n i) (O.s t) := by
    by_cases hh : ∃ x y, Cut φ ((i+1:ℝ)*B.w) x ∧ Cut φ ((i+2:ℝ)*B.w) y
    · obtain ⟨x,y,hx,hy⟩ := hh
      obtain ⟨hx',hy'⟩ := later B hz' hx hy
      obtain ⟨hj,t,ht,hm⟩ := I.reading O B ha hx' hy' hp (h i x y hx hy)
      have hh : (i+1:ℝ)*B.w ≤ φ t := by
        apply no_reverse hturn.2.1 hturn.2.2 _ _ hx.1 hx.2.1.ge ht.1
        · have := B.turn
          exact ne_of_lt (by nlinarith [(Nat.cast_nonneg (α := ℝ) i)])
        · exact fun s hs he => mul_pos (O.pos _ hs.le)
            (hup (i+1) s hs (by push_cast; exact he))
      refine ⟨t,fun r s hr hs => ⟨hj,?_,?_,hh,hm⟩⟩
      · exact (hr.2.2 _ hx.1 hx.2.1.ge).trans ht.1
      exact ht.2.trans (hy.2.2 _ hs.1 hs.2.1.ge)
    exact ⟨0,fun x y hx hy => False.elim (hh ⟨x,y,hx,hy⟩)⟩
  choose t H using pass
  refine ⟨t,n,fun i x y hx hy => (H i x y hx hy).2,fun hinf m hm => hd hinf e m ?_⟩
  filter_upwards [hm] with i hi
  obtain ⟨x,hx⟩ := hinf i
  obtain ⟨y,hy⟩ := hinf (i+1)
  rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at hy
  exact ⟨(H i x y hx hy).1,hi⟩

end Inspection
end Stability.Radial.Lift
