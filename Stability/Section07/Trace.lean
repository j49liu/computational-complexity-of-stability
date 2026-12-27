import Stability.Section07.Passage

/-! Decomposing a selected orbit into protected passages. The induction
uses first hits of fixed levels of the argument. The last interval can
end at any time, including during a reversal inside an inspection box. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Filter Topology Real Set
namespace Chart
open Budget

variable {n e : ℕ} {K : ℝ} {F : Space n → Space n} {x : Space n}
  {A : Law F} {B : Frame e K} {b : Budget}
  {u : ℝ → Space n} {φ σ : ℝ → ℝ} {i : ℕ}
  (h : Chart A B b i u φ σ) (g : A.Angle x u φ)
include h g

/-- Take the initial time for level zero and the first cut for
each subsequent level. -/
private theorem start (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (he : j*B.w ≤ φ t) :
    ∃ a, 0 ≤ a ∧ a ≤ t ∧ j * B.w ≤ φ a ∧
      ((j = 0 ∧ a = 0) ∨ Cut φ (j*B.w) a) := by
  cases j with
  | zero =>
    exact ⟨0,le_rfl,ht,by simpa using h.init.1.le,Or.inl ⟨rfl,rfl⟩⟩
  | succ j =>
    have hl : φ 0 ≤ (j.succ:ℝ)*B.w := by
      have hw := B.turn
      push_cast
      linarith [h.init.2,show 0 ≤ (j:ℝ)*B.w by positivity]
    obtain ⟨a,ha⟩ := Cut.exists_of_reaches g.cont hl ht he
    exact ⟨a,ha.1,ha.2.2 t ht he,ha.2.1.ge,Or.inr ha⟩

theorem trace (hQ : radius x ^ 2 = B.S.q i) {t : ℝ} (ht : 0 ≤ t) :
    Barrier.Trace (B.S.q i) B.δ B.w
      (scaleFactor (B.S.q i) A.d * (loss A.γ A.d * (2*B.S.q i)^(A.k-4*A.J)))
      (scaleFactor (B.S.q i) A.d * (b.speed A.J * B.S.q i^(8*A.J)))
      (b.duration (B.T i)) (radius (u t)) := by
  let P := Barrier.Passage (B.S.q i) B.δ B.w
    (scaleFactor (B.S.q i) A.d * (loss A.γ A.d * (2*B.S.q i)^(A.k-4*A.J)))
    (scaleFactor (B.S.q i) A.d * (b.speed A.J * B.S.q i^(8*A.J)))
    (b.duration (B.T i))
  let L := level u φ B.w
  have chain (j : ℕ) (s : ℝ) (hs : (j = 0 ∧ s = 0) ∨ Cut φ (j*B.w) s) :
      Relation.ReflTransGen (fun y z => P y (z-B.w)) (L 0 0) (L j s) := by
    induction j generalizing s with
    | zero =>
      have he : s = 0 := by
        rcases hs with he | he
        · exact he.2
        exact le_antisymm (he.2.2 0 le_rfl (by simpa using h.init.1.le)) he.1
      subst s
      exact .refl
    | succ j ih =>
      have hs' := hs.resolve_left (fun h₀ => Nat.succ_ne_zero _ h₀.1)
      have hh : φ s = (j+1:ℝ)*B.w := by simpa using hs'.2.1
      obtain ⟨a,ha,has,hle,hst⟩ := h.start g j hs'.1 (by linarith [B.turn])
      refine (ih a hst).tail ?_
      have hp := h.passage g j ha has (fun v hv => ⟨h.stays g j ha hv.1 hle,
        by simpa using hs'.before (ha.trans hv.1) hv.2⟩)
      change P (L j a) (L j.succ s-B.w)
      rw [show L j.succ s-B.w = L j s by unfold L level; push_cast; ring]
      exact hp
  have hw := B.turn
  have hφ : 0 ≤ φ t := by
    simpa using h.stays g 0 le_rfl ht (by simpa using h.init.1.le)
  let m := ⌊φ t / B.w⌋₊
  have hm : m * B.w ≤ φ t := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hφ hw.le))
  have hm' : φ t < (m+1:ℝ)*B.w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  obtain ⟨a,ha,hat,hle,hst⟩ := h.start g m ht hm
  refine ⟨L 0 0,L m a,L m t,?_,chain m a hst,h.passage g m ha hat ?_,g.pos ht,?_⟩
  · unfold L level
    rw [g.sol.1,← hQ,log_pow]
    push_cast
    linarith [h.init.2]
  · intro v hv
    refine ⟨h.stays g m ha hv.1 hle,?_⟩
    by_contra! h'
    have he := h.stays g (m+1) (ha.trans hv.1) hv.2 (by simpa using h'.le)
    exact hm'.not_ge (by simpa using he)
  unfold L level
  linarith

theorem protected_orbit (hQ : radius x ^ 2 = B.S.q i)
    (hk : b.threshold B.R B.w A.γ A.d A.J (by linarith [B.large]) B.turn A.damping ≤ A.k) :
    Protected (B.S.q i) (radius ∘ u) := by
  have hq := B.S.pos i
  have hle : B.S.q i ≤ 1/B.R^(B.T i+1) :=
    Angle.scale_bound zero_lt_one le_rfl (by linarith [B.large]) e _
  have hg := A.damping
  have hv := b.speed_pos A.J
  have hc := b.threshold_spec (by linarith [B.large] : 2 < B.R) B.turn A.damping hk hq hle
  exact ⟨_,_,_,_,_,B.positive,B.turn,B.short,by unfold scaleFactor; positivity,
    by unfold scaleFactor loss; positivity,hc,fun _ ht => h.trace g hQ ht⟩

end Chart
end Stability.Radial
