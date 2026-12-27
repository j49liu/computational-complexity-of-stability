import Stability.Section02.LocalChart

/-! # Computing the Taylor coefficients in the unit chart

Writing s for the scale, the normalized series is that of x ↦ F(s x).
All its cutoff calls have radius two, corresponding to 2s in the input.
We keep physical time by evaluating that series at chart e x. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Euler Scalar.Numeric

variable {n e : ℕ} {p : Program n} {A : Multi n → Space n} {F : Space n → Space n}
  {α : Type} [Primcodable α]

private def times (c : QCode) (v : VectorCode n) : VectorCode n :=
  (Encodable.encode (mulQ c (Net.unpack v.1).1,mulQ c (Net.unpack v.1).2),
    fun j => mulQ c (v.2 j))

private theorem times_pr {c : α → QCode} {v : α → VectorCode n}
    (hc : Primrec c) (hv : Primrec v) : Primrec (fun x => times (c x) (v x)) := by
  have hu := Net.unpack_pr.comp (Primrec.fst.comp hv)
  exact (Primrec.encode.comp ((mulQ_pr.comp hc (Primrec.fst.comp hu)).pair
    (mulQ_pr.comp hc (Primrec.snd.comp hu)))).pair (tuple_pr (fun i =>
      mulQ_pr.comp hc (Primrec.fin_app.comp (Primrec.snd.comp hv) (.const i))))

private theorem read_times (c : QCode) (v : VectorCode n) :
    read (times c v) = val c • read v := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp only [Power.read,times,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
      Fin.zero_eta,Fin.mk_one,Net.pt_zero,Net.pt_one,Net.unpack_encode,mul_val]
  funext i
  simp [Power.read,times,mul_val]

set_option maxHeartbeats 1000000 in
def unitProgram (p : Program n) : Program n where
  coeff e k v := ∃ w : ℕ, p.coeff e.unpair.2 k (stored n w) ∧
    times (Net.rat 1 ((factor e)^degree k)) (stored n w) = v
  cutoff e R d N := R = 2 ∧ p.cutoff e.unpair.2 (query e) d N
  coeff_re := by
    apply enum_exists
    have ho := Primrec.fst (α := ℕ × Multi n × VectorCode n) (β := ℕ)
    have he := Primrec.fst.comp ho
    have hk := Primrec.fst.comp (Primrec.snd.comp ho)
    have hc := Net.rat_pr.comp (.const 1)
      (Net.Series.pow_pr.comp (factor_pr.comp he) ((degree_pr n).comp hk))
    have hp := pre p.coeff_re ((Primrec.snd.comp (Primrec.unpair.comp he)).pair
      (hk.pair ((stored_pr n).comp .snd)))
    have ht := times_pr hc ((stored_pr n).comp .snd)
    have hv := Primrec.snd.comp (Primrec.snd.comp ho)
    exact both hp (Primrec.eq.comp ht hv).computablePred.to_re
  cutoff_re := by
    have he := Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ)
    have hq := (Primrec.snd.comp (Primrec.unpair.comp he)).pair
      ((query_pr.comp he).pair (Primrec.snd.comp .snd))
    have ht := pre p.cutoff_re hq
    exact both (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 2)).computablePred.to_re ht

def normalized (e : ℕ) (A : Multi n → Space n) (k : Multi n) :=
  (scale e)^degree k • A k

def rescale (e : ℕ) (F : Space n → Space n) (x : Space n) := F (scale e • x)

def extension (e : ℕ) (F : Space n → Space n) := rescale e F ∘ chart e

theorem extension_eq {x : Space n} (h : ‖x‖ ≤ scale e) : extension e F x = F x := by
  rw [extension,Function.comp_apply,rescale,chart_eq h]

structure UnitName (p : Program n) (e : ℕ) (A : Multi n → Space n)
    (F : Space n → Space n) : Prop where
  represents : ∀ x, ‖x‖ ≤ 1 → HasSum (fun k => monomial x k • A k) (F x)
  get : ∀ k, ∃ v, p.coeff e k v
  exactCoeff : ∀ k v, p.coeff e k v → read v = A k
  stop : ∀ d, 0 < d → ∃ N, p.cutoff e 2 d N
  tail : ∀ d, 0 < d → ∀ R N, p.cutoff e R d N → R = 2 ∧ AbsoluteTail A 2 d N

theorem Name.unit (h : Name p e A F) :
    UnitName (unitProgram p) e (normalized e A) (rescale e F) := by
  have hs := scale_pos e
  constructor
  · intro x hx
    have hr : ‖scale e • x‖ < radius e := by
      rw [norm_smul,Real.norm_of_nonneg hs.le]
      exact (mul_le_of_le_one_right hs.le hx).trans_lt (scale_lt e)
    unfold rescale
    convert h.represents _ hr using 1
    funext k
    rw [normalized,smul_smul,mono_vec,mono_vec,map_smul,degree_vec]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [mul_comm]
  · intro k
    obtain ⟨w,hw⟩ := h.get k
    obtain ⟨j,hj⟩ := store w
    exact ⟨_,j,hj.symm ▸ hw,rfl⟩
  · rintro k _ ⟨w,hw,rfl⟩
    rw [read_times,h.exactCoeff _ _ hw,Net.rat_val,normalized,scale,div_pow,one_pow,
      Nat.cast_one,Nat.cast_pow]
  · intro d hd
    obtain ⟨N,hN⟩ := h.stop _ (query_lt e) d hd
    exact ⟨N,rfl,hN⟩
  · rintro d hd R N ⟨hR,hN⟩
    refine ⟨hR,fun s hdeg => ?_⟩
    have ht := h.tail _ (query_lt e) d hd N hN s hdeg
    rw [query_eq] at ht
    simp only [normalized,norm_smul,Real.norm_of_nonneg (pow_nonneg hs.le _),
      Nat.cast_ofNat,← mul_assoc,← mul_pow]
    exact ht

end Stability.LocalTaylor
