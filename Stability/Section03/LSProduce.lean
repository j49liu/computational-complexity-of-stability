import Stability.Section03.LSLists

/-! Algebra of realizable families and changes of scale. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology ContDiff Stability.Pulses.Lie Real

def scale (U : Family) (a : Factor) (n : ℕ) : Family :=
  fun e t x => (a e t * c^n) • U e t x

/-- The extra power of the common elapsed time can be chosen arbitrarily
above a fixed threshold. The input-dependent multiplier is legal. -/
def Produces (U : Family) :=
  ∃ K : ℕ, ∀ n, K ≤ n → ∀ a, Legal a → Realizes (scale U a n)

variable {U V : Family} {a b : Factor} {n m : ℕ}

theorem Produces.congr (h : Produces U) (he : ∀ e t x, U e t x = V e t x) :
    Produces V := (show U = V by funext e t x; exact he e t x) ▸ h

theorem Produces.add (h : Produces U) (k : Produces V) : Produces (U + V) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨max i j,fun n hn a ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  exact ((hi n h₁ a ha).add (hj n h₂ a ha)).congr (by intros; simp [scale,smul_add])

theorem Produces.scale (h : Produces U) (hb : Legal b) (m : ℕ) :
    Produces (scale U b m) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun n hn a ha => (hi (n+m) (by omega) _ (ha.mul hb)).congr ?_⟩
  intros
  simp only [Word.scale,smul_smul,pow_add]
  congr 1
  ring

theorem c_ne : c ≠ 0 := by unfold c; positivity

theorem Produces.diff (h : Produces U) (e : ℕ) (t : Time) (x : State) :
    DifferentiableAt ℝ (U e t) x := by
  obtain ⟨i,hi⟩ := h
  have h₁ := ((hi i le_rfl _ legal_one).regular e t x).differentiableAt (by simp)
  have h₂ := h₁.const_smul (c^i)⁻¹
  have he : (fun y => (c^i)⁻¹ • Word.scale U 1 i e t y) = U e t := by
    funext y
    simp [Word.scale,smul_smul,c_ne]
  rw [← he]
  exact h₂

theorem comm_scale (hu : ∀ e t x, DifferentiableAt ℝ (U e t) x)
    (hv : ∀ e t x, DifferentiableAt ℝ (V e t) x)
    (h : Realizes (scale U a n)) (k : Realizes (scale V b m)) :
    Realizes (scale (comm U V) (fun e t => a e t * b e t) (n+m)) := by
  refine (h.comm k).congr ?_
  intro e t x
  simp only [scale,comm,bracket]
  rw [show scale V b m e t = (b e t * c^m) • V e t by rfl,
      show scale U a n e t = (a e t * c^n) • U e t by rfl]
  rw [((hv e t x).hasFDerivAt.const_smul (b e t * c^m)).fderiv,
      ((hu e t x).hasFDerivAt.const_smul (a e t * c^n)).fderiv]
  simp only [smul_apply,map_smul,smul_sub,smul_smul,pow_add]
  congr 2 <;> ring

theorem Produces.comm (h : Produces U) (k : Produces V) : Produces (comm U V) := by
  have hu := h.diff
  have hv := k.diff
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j,fun n hn a ha => ?_⟩
  have hr := comm_scale hu hv (hi (n-j) (by omega) a ha) (hj j le_rfl _ legal_one)
  rw [Nat.sub_add_cancel (by omega : j ≤ n)] at hr
  exact hr.congr (by intros; simp [Word.scale])

theorem Produces.pull (h : Produces U) (l : Letter) (A B : ℕ → Time → State → State)
    (hA : ∀ e t ε x, (l.op e t).run (ε,x) = A e t x)
    (hB : ∀ e t ε x, (l.op e t).undo (ε,x) = B e t x)
    (hb : ∀ e t x, ContDiffAt ℝ ∞ (B e t) x) : Produces (pull U A B) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun n hn a ha => ((hi n hn a ha).pull l A B hA hB hb).congr ?_⟩
  intros
  simp [Word.pull,Word.scale]

theorem dRad {U : State → State} {x : State} (h : DifferentiableAt ℝ U x) (r : ℝ) :
    fderiv ℝ U x (r,0) = r •
      (deriv (fun z => (U (z,x.2)).1) x.1,deriv (fun z => (U (z,x.2)).2) x.1) := by
  have hd := h.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,x.2)) x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  rw [show ((r,0):State) = r • ((1,0):State) by ext <;> simp,map_smul]
  congr 1
  apply Prod.ext
  · simpa using hd.hasFDerivAt.fst.hasDerivAt.deriv.symm
  · simpa using hd.hasFDerivAt.snd.hasDerivAt.deriv.symm

theorem dAng {U : State → State} {x : State} (h : DifferentiableAt ℝ U x) (r : ℝ) :
    fderiv ℝ U x (0,r) = r •
      (deriv (fun z => (U (x.1,z)).1) x.2,deriv (fun z => (U (x.1,z)).2) x.2) := by
  have hd := h.hasFDerivAt.comp_hasDerivAt (f := fun z => (x.1,z)) x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  rw [show ((0,r):State) = r • ((0,1):State) by ext <;> simp,map_smul]
  congr 1
  apply Prod.ext
  · simpa using hd.hasFDerivAt.fst.hasDerivAt.deriv.symm
  · simpa using hd.hasFDerivAt.snd.hasDerivAt.deriv.symm

end Stability.Pulses.Word
