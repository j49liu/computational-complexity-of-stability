import Stability.Section03.LSSchedule

/-! Comparing the successive section points with the exact prefixes
of the list. The accumulated error keeps both points in the strip. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set

theorem lipschitz {b B : ℝ} {k : Kind} {x y : State} (hb : |b| ≤ B)
    (hx : Safe k b x) (hy : Safe k b y) :
    ‖k.atTime b x - k.atTime b y‖ ≤ (4+exp 1+B)*‖x-y‖ := by
  let z := fun s : ℝ => y + s • (x-y)
  have hz (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : HasDerivAt z (x-y) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (x-y)).const_add y
  have hs (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Safe k b (z s) ∧ |b| ≤ B := by
    refine ⟨⟨fun hk => ?_,hx.2⟩,hb⟩
    simp only [z,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hx.1 hk) h.1,
      mul_le_mul_of_nonneg_left (hy.1 hk) (sub_nonneg.mpr h.2)]
  have h := transport_bound (u := fun _ => b) (r := fun _ => 0) (v := fun _ => x-y)
    (δ := ‖x-y‖) zero_le_one ((abs_nonneg b).trans hb) hz
    (fun s _ => by simpa using hasDerivAt_const s b) hs (fun _ _ => by simp)
  simpa [z, add_sub_cancel] using h

def checkpoint (w : List Letter) (p : Input) (H i : ℕ) :=
  (eval (w.take i) p.e p.t).run (small p H,p.x)

theorem step {w : List Letter} (p : Input) (H : ℕ) (i : Fin w.length) :
    checkpoint w p H (i.val+1) =
      (w.get i).path p.e p.t (small p H) (checkpoint w p H i) c := by
  rw [checkpoint,List.take_succ_eq_append_getElem i.isLt,eval_append]
  rfl

theorem compare_word {w : List Letter} {H : ℕ} {p : Input}
    {x : ℕ → State} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (h₀ : x 0 = p.x)
    (hs : ∀ i : Fin w.length, ∀ y : State, ‖x i-y‖ ≤ 1 →
      SafeThroughout (w.get i) (⟨p.e,p.t,y⟩,small p H) B)
    (he : ∀ i : Fin w.length,
      ‖x (i.val+1) - (w.get i).path p.e p.t (small p H) (x i) c‖ ≤ δ)
    (ht : w.length * (4+exp 1+B)^w.length * δ ≤ 1) :
    ‖x w.length - result w p (small p H)‖ ≤ w.length * (4+exp 1+B)^w.length * δ := by
  let L := 4+exp 1+B
  have hL : 1 ≤ L := by unfold L; linarith [exp_pos 1]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have h (n : ℕ) (hn : n ≤ w.length) :
      ‖x n - checkpoint w p H n‖ ≤ n * L^n * δ := by
    induction n with
    | zero =>
      have h0 : checkpoint w p H 0 = p.x := rfl
      simp [h₀,h0]
    | succ n ih =>
      have h₁ := ih (by omega)
      have h₂ : ‖x n - checkpoint w p H n‖ ≤ 1 := by
        apply h₁.trans
        apply le_trans _ ht
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (Nat.cast_le.mpr (by omega)) (pow_le_pow_right₀ hL (by omega))
            (by positivity) (by positivity)) hδ
      let i : Fin w.length := ⟨n,hn⟩
      have hc : c ∈ Icc (0:ℝ) c := ⟨c_pos.le,le_rfl⟩
      have hu := hs i (x n) (by simp [i]) c hc
      have hv := hs i (checkpoint w p H n) h₂ c hc
      have h₃ := lipschitz hu.2 hu.1 hv.1
      have h₄ := dist_triangle (x (n+1))
        ((w.get i).path p.e p.t (small p H) (x n) c) (checkpoint w p H (n+1))
      simp only [dist_eq_norm] at h₄
      apply h₄.trans
      rw [show checkpoint w p H (n+1) = _ from step p H i]
      calc
        _ ≤ δ + L*(n*L^n*δ) := add_le_add (he i)
          (h₃.trans (mul_le_mul_of_nonneg_left h₁ hL₀))
        _ ≤ L^(n+1)*δ + L*(n*L^n*δ) :=
          add_le_add (le_mul_of_one_le_left hδ (one_le_pow₀ hL)) le_rfl
        _ = _ := by rw [Nat.cast_succ,pow_succ]; ring
  have hm := h w.length le_rfl
  rw [checkpoint,List.take_length] at hm
  exact hm

end Stability.Pulses.Word
