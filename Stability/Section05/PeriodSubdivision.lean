import Stability.Section05.PeriodSectors

/-! # Trace invariance across the eight moving pieces -/
noncomputable section
namespace Stability.Period.Surface
open Set Pole
open scoped Matrix.Norms.Operator

def chain (f : ℕ → M) : ℕ → M
  | 0 => 1
  | k+1 => f k * chain f k

def stage (s : ℝ) (k : ℕ) := mon (field conn (part unit k) (side k) s)
def corner (k : ℕ) := edge conn ((part unit k).p 0) ((side k).p 0)

theorem chain_deform (k : ℕ) (hk : k ≤ 8) :
    linked (fun s => chain (stage s) k) (corner 0) (corner k) := by
  induction k with
  | zero =>
    intro s _
    simp [chain]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have h := deformation connection (sector_safe k hk)
    rw [part_join,side_join] at h
    exact h.comp (ih (by omega))

theorem trace_deform :
    (chain (fun k => mon (pull conn (part unit k))) 8).trace =
      (chain (fun k => mon (pull conn (side k))) 8).trace := by
  have h := chain_deform 8 le_rfl
  have he : corner 8 = corner 0 := by
    unfold corner
    rw [← part_join 7,← side_join 7,part_end,side_end]
  rw [he] at h
  obtain ⟨P,Q,hpq,h₁⟩ := h.closed (edge_cont connection (sector_safe 0 (by decide))
    (left_mem_Icc.mpr zero_le_one))
  have h₂ := congrArg Matrix.trace h₁
  rw [Matrix.trace_mul_cycle,hpq,one_mul] at h₂
  unfold stage at h₂
  simpa only [field_one,field_zero] using h₂.symm

theorem pull_cont {P : Path} (hn : ∀ t ∈ Picard.I, P.p t ≠ 0) :
    ContinuousOn (pull conn P) Picard.I := by
  intro t ht
  exact (((conn_smooth _ (hn t ht)).continuousAt.comp (f := P.p) P.hp.continuousAt).clm_apply
    P.hv.continuousAt).continuousWithinAt

theorem unit_cont : ContinuousOn (pull conn unit) Picard.I := by
  apply pull_cont
  intro t _ hh
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp [unit] at hx hy
  have h := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  rw [hx,hy] at h
  norm_num at h

theorem chain_circle (k : ℕ) (hk : k ≤ 8) :
    chain (fun j => mon (pull conn (part unit j))) k =
    fundamental (pull conn unit) (k / 8) := by
  let U := fundamental (pull conn unit)
  have hu : Parallel (pull conn unit) U := fundamental_solves unit_cont
  induction k with
  | zero =>
    rw [chain,Nat.cast_zero,zero_div]
    exact hu.1.symm
  | succ k ih =>
    have hn : ContinuousOn (pull conn (part unit k)) Picard.I := by
      apply pull_cont
      intro t ht
      simpa [position,lerp] using sector_safe k hk 0 (left_mem_Icc.mpr zero_le_one) t ht
    have hd (t) (ht : t ∈ Picard.I) :
        HasDerivAt (fun s : ℝ => U ((k+s)/8))
          (pull conn (part unit k) t * U ((k+t)/8)) t := by
      have hk' : (k:ℝ) + 1 ≤ 8 := by exact_mod_cast hk
      have ht' : ((k:ℝ)+t)/8 ∈ Picard.I := by
        constructor <;> linarith [ht.1,ht.2,Nat.cast_nonneg (α := ℝ) k]
      have hv := (hu.2 _ ht').scomp t (((hasDerivAt_id' t).const_add (k:ℝ)).div_const 8)
      rw [one_div] at hv
      simp only [part,pull,map_smul,smul_mul_assoc]
      exact hv
    have hh := mon_mul (U := fun s => U ((k+s)/8)) hn hd
    rw [add_zero] at hh
    rw [chain,ih (by omega),Nat.cast_succ]
    exact hh

theorem unit_trace : (mon (pull conn unit)).trace =
    (chain (fun k => mon (pull conn (side k))) 8).trace := by
  rw [← trace_deform,chain_circle 8 le_rfl]
  norm_num [mon]

end Stability.Period.Surface
