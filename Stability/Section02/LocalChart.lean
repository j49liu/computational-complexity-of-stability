import Plane.CubeTaylorUpper

/-! # Local Taylor names on rational cubes

The outer pair of an index contains the radius code and the two program
indices. Positive rationals are encoded by pairs (a,b) for (a+1)/(b+1).
The cutoff program can be partial outside the given convergence cube.
Only a single strictly smaller radius is used in the Euler tests. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Euler Scalar.Numeric

variable {n : ℕ}

def rat (u : ℕ) : ℝ := ((u.unpair.1:ℝ)+1) / ((u.unpair.2:ℝ)+1)
def radius (e : ℕ) := rat e.unpair.1
def factor (e : ℕ) := 4 * e.unpair.1.unpair.2 + 4
def query (e : ℕ) := Nat.pair 1 (4 * e.unpair.1.unpair.2 + 3)
def scale (e : ℕ) : ℝ := 1 / factor e

theorem rat_pos (u : ℕ) : 0 < rat u := by unfold rat; positivity
theorem factor_pos (e : ℕ) : 0 < factor e := by unfold factor; omega
theorem scale_pos (e : ℕ) : 0 < scale e := by
  have := factor_pos e
  unfold scale
  positivity

theorem query_eq (e : ℕ) : rat (query e) = 2 * scale e := by
  unfold query rat scale factor
  rw [Nat.unpair_pair]
  dsimp
  push_cast
  ring

theorem query_lt (e : ℕ) : rat (query e) < radius e := by
  rw [query_eq]
  unfold radius rat scale factor
  push_cast
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) e.unpair.1.unpair.1,
    Nat.cast_nonneg (α := ℝ) e.unpair.1.unpair.2,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) e.unpair.1.unpair.1)
      (Nat.cast_nonneg (α := ℝ) e.unpair.1.unpair.2)]

theorem scale_lt (e : ℕ) : scale e < radius e := by
  have h := query_lt e
  rw [query_eq] at h
  linarith [scale_pos e]

theorem factor_pr : Primrec factor :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .unpair)))) (.const 4)

theorem query_pr : Primrec query :=
  Primrec₂.natPair.comp (.const 1) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .unpair)))) (.const 3))

def Tail (A : Multi n → Space n) (r : ℝ) (d N : ℕ) :=
  ∀ s : Finset (Multi n), (∀ k ∈ s, N ≤ degree k) →
    ∑ k ∈ s, r ^ degree k * ‖A k‖ ≤ (1:ℝ)/2^d

structure Name (p : Program n) (e : ℕ) (A : Multi n → Space n)
    (F : Space n → Space n) : Prop where
  represents : ∀ x, ‖x‖ < radius e → HasSum (fun k => monomial x k • A k) (F x)
  get : ∀ k, ∃ v, p.coeff e.unpair.2 k v
  exactCoeff : ∀ k v, p.coeff e.unpair.2 k v → read v = A k
  stop : ∀ u, rat u < radius e → ∀ d, 0 < d → ∃ N, p.cutoff e.unpair.2 u d N
  tail : ∀ u, rat u < radius e → ∀ d, 0 < d → ∀ N, p.cutoff e.unpair.2 u d N →
    Tail A (rat u) d N

/-- Charts use the unit cube. Saturating a coordinate keeps every query
within the chart, even for Euler steps far outside the original cube. -/
def sat (x : ℝ) := min (max x (-1)) 1

def clip (x : Space n) : Space n := sep n (fun i => sat ((sep n).symm x i))

theorem clip_le (x : Space n) : ‖clip x‖ ≤ 1 := by
  rw [clip,LinearIsometryEquiv.norm_map]
  apply (pi_norm_le_iff_of_nonneg one_pos.le).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (le_max_right ..) (by norm_num),min_le_right ..⟩

theorem clip_eq {x : Space n} (h : ‖x‖ ≤ 1) : clip x = x := by
  apply (sep n).symm.injective
  rw [clip,LinearIsometryEquiv.symm_apply_apply]
  funext i
  obtain ⟨hl,hr⟩ := abs_le.mp ((norm_le_pi_norm ((sep n).symm x) i).trans
    (((sep n).symm.norm_map _).trans_le h))
  rw [sat,max_eq_left hl,min_eq_left hr]

theorem clip_lip (x y : Space n) : ‖clip x - clip y‖ ≤ ‖x-y‖ := by
  have hl : LipschitzWith 1 sat := by
    unfold sat
    simpa [id] using (LipschitzWith.id.max (LipschitzWith.const (-1:ℝ))).min
      (LipschitzWith.const (1:ℝ))
  rw [clip,clip,← map_sub,LinearIsometryEquiv.norm_map,← (sep n).symm.norm_map (x-y),map_sub]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have he := hl.dist_le_mul ((sep n).symm x i) ((sep n).symm y i)
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at he
  exact he.trans (norm_le_pi_norm ((sep n).symm x - (sep n).symm y) i)

def chart (e : ℕ) (x : Space n) := clip ((factor e : ℝ) • x)

theorem chart_lip (e : ℕ) (x y : Space n) :
    ‖chart e x - chart e y‖ ≤ factor e * ‖x-y‖ := by
  refine (clip_lip _ _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_natCast]

theorem chart_eq {e : ℕ} {x : Space n} (h : ‖x‖ ≤ scale e) :
    scale e • chart e x = x := by
  have hB : (0:ℝ) < factor e := by exact_mod_cast factor_pos e
  have hx : ‖(factor e : ℝ) • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_natCast,mul_comm]
    exact (le_div_iff₀ hB).mp h
  rw [chart,clip_eq hx,smul_smul,scale,div_mul_cancel₀ _ hB.ne',one_smul]

private def satQ (q : QCode) := if ltQ q (negQ (natQ 1)) then negQ (natQ 1)
  else if ltQ (natQ 1) q then natQ 1 else q

private theorem satQ_pr : Primrec satQ :=
  Primrec.ite (ltQ_pr.comp .id (.const _)) (.const _)
    (Primrec.ite (ltQ_pr.comp (.const _) .id) (.const _) .id)

private theorem satQ_val (q : QCode) : val (satQ q) = sat (val q) := by
  simp only [satQ,sat,ltQ_iff,nat_val,neg_val,Nat.cast_one]
  split_ifs with h h'
  · rw [neg_val,nat_val,Nat.cast_one,max_eq_right h.le,min_eq_left (by norm_num)]
  · rw [nat_val,Nat.cast_one,max_eq_left (le_of_not_gt h),min_eq_right h'.le]
  rw [max_eq_left (le_of_not_gt h),min_eq_left (le_of_not_gt h')]

def chartIndex (n e i : ℕ) := Cube.encode (n := n+2) (fun j =>
  satQ (mulQ (natQ (factor e)) (Cube.unpack (n+2) i j)))

theorem chartIndex_pr (n : ℕ) : Primrec₂ (chartIndex n) := by
  change Primrec (fun z : ℕ × ℕ => chartIndex n z.1 z.2)
  apply (Cube.encode_pr (n+2)).comp
  apply tuple_pr
  intro i
  exact satQ_pr.comp (mulQ_pr.comp (natQ_pr.comp (factor_pr.comp .fst))
    (Primrec.fin_app.comp ((Cube.unpack_pr _).comp .snd) (.const i)))

@[simp] theorem chart_point (n e i : ℕ) : point n (chartIndex n e i) = chart e (point n i) := by
  apply (sep n).symm.injective
  funext j
  simp only [point,chartIndex,chart,clip,Cube.pt,Cube.unpack_encode,satQ_val,mul_val,nat_val,
    map_smul,LinearIsometryEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]

end Stability.LocalTaylor
