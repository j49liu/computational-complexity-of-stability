import Stability.Section03.LSCost

/-! Short segments and complete turns of the driven angular equation. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set

structure Trajectory (w : List Letter) (e H N : ℕ) (t : Time)
    (x : ℝ → State) (v : ℝ → State) (d : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn v (Icc a b)
  deriv : ∀ s ∈ Icc a b, HasDerivAt x (v s) s
  ode : ∀ s ∈ Icc a b, v s = driven w center H N ⟨e,t,x s⟩ s (d s)
  perturb : ∀ s ∈ Icc a b, |(x s).1| ≤ (t:ℝ) → |d s| ≤ ((t:ℝ)^N)⁻¹

def drift (n : ℕ) (T : ℝ) := 1/T^2 * ((1+n)*c)

structure Conditions (w : List Letter) (e H N K L : ℕ) (t : Time) : Prop where
  large : 1 ≤ (t:ℝ)
  exponent : 2 ≤ N
  small : drift w.length t < 1
  bounds : ∀ y : State, |y.1| ≤ (t:ℝ) →
    Controlled w K H ⟨e,t,y⟩ ∧ ∀ l ∈ w, SafeThroughout l (⟨e,t,y⟩,((t:ℝ)^H)⁻¹)
      ((t:ℝ)^L)

variable {w : List Letter} {e H N K L : ℕ} {t : Time}
  {x v : ℝ → State} {d : ℝ → ℝ} {a b : ℝ}

theorem Trajectory.partial (h : Trajectory w e H N t x v d a b)
    (hc : Conditions w e H N K L t) (hi : |(x a).1| + 1 ≤ (t:ℝ))
    {s : ℝ} (hs : s ∈ Icc a b) (hl : s ≤ a + c) :
    |(x s).1 - (x a).1| ≤ drift w.length t := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  apply partial_turn (K := K) (H := H) (N := N) (e := e) (α := center) (t := t)
    (R := |(x a).1|) (d := d) hs.1 hl (h.cont.mono hsub)
    (fun _ hu => h.deriv _ (hsub hu)) (fun _ hu => h.ode _ (hsub hu))
    (fun y hy => (hc.bounds y (hy.trans hi)).1) _ le_rfl hc.small
  intro u hu hr
  apply (h.perturb u (hsub hu) (hr.trans hi)).trans
  have ht := t.property
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ hc.large hc.exponent)

theorem Trajectory.compare (h : Trajectory w e H N t x v d 0 c) (hw : 0 < w.length)
    (hc : Conditions w e H N K L t) (hi : |(x 0).1| + 2 ≤ (t:ℝ))
    {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ i : Fin w.length,
      (∀ θ ∈ Icc (cut w.length i) (cut w.length (i.val+1)), ∀ j : Fin w.length, j ≠ i →
        kernel t N (center j) θ ≤ A/(t:ℝ)^N) ∧
      let r := remaining (kernel t N (center i)) (cut w.length (i.val+1)) (cut w.length i)
      r ≤ c ∧ c - r ≤ A/(t:ℝ)^N)
    (ht : w.length * (4+exp 1+(t:ℝ)^L)^w.length *
      cost w.length K L N A t ≤ 1) :
    let p : Input := ⟨e,t,x 0⟩
    ‖x c - result w p (small p H)‖ ≤ w.length * (4+exp 1+(t:ℝ)^L)^w.length *
      cost w.length K L N A t := by
  have hp := t.property
  have hrad (s : ℝ) (hs : s ∈ Icc (0:ℝ) c) : |(x s).1| + 1 ≤ (t:ℝ) := by
    have h' := h.partial hc (by linarith) hs (by linarith [hs.2])
    linarith [abs_sub_abs_le_abs_sub (x s).1 (x 0).1,hc.small]
  have sub (i : Fin w.length) : Icc (cut w.length i) (cut w.length (i.val+1)) ⊆ Icc 0 c :=
    Icc_subset_Icc (cut_mem i).1 (cut_mem i).2.2.2
  have ht' (i : Fin w.length) : cut w.length i < cut w.length (i.val+1) :=
    (cut_mem i).2.1.trans (cut_mem i).2.2.1
  let p : Input := ⟨e,t,x 0⟩
  let z := fun i : ℕ => x (cut w.length i)
  have hδ : 0 ≤ cost w.length K L N A t := by unfold cost; have := c_pos; positivity
  have hs : ∀ i : Fin w.length, ∀ y : State, ‖z i-y‖ ≤ 1 →
      SafeThroughout (w.get i) (⟨p.e,p.t,y⟩,small p H) ((t:ℝ)^L) := by
    intro i y hy
    apply (hc.bounds y _).2 _ (w.get_mem i)
    have hr : |(z i).1| + 1 ≤ (t:ℝ) :=
      hrad _ (sub i (left_mem_Icc.mpr (ht' i).le))
    have hh : |(z i).1-y.1| ≤ 1 := (le_max_left _ _).trans hy
    linarith [abs_sub_abs_le_abs_sub y.1 (z i).1,abs_sub_comm y.1 (z i).1]
  have he : ∀ i : Fin w.length,
      ‖z (i.val+1) - (w.get i).path p.e p.t (small p H) (z i) c‖ ≤ cost w.length K L N A t := by
    intro i
    have hr (s : ℝ) (hs : s ∈ Icc (cut w.length i) (cut w.length (i.val+1))) :
        |(x s).1| ≤ (t:ℝ) := by linarith [hrad s (sub i hs)]
    apply (driven_slot (x := x) (v := v) (d := d) (L := L) (K := K)
      (α := center) (H := H) (e := e) (N := N) (t := t) i (ht' i)
      (fun _ hu => h.deriv _ (sub i hu)) (fun _ hu => h.ode _ (sub i hu))
      (fun _ hu => h.perturb _ (sub i hu) (hr _ hu))
      (fun _ hu => (hc.bounds _ (hr _ hu)).1)
      (fun _ hu => (hc.bounds _ (hr _ hu)).2 _ (w.get_mem i)) hA
      (htail i).1 (htail i).2).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by linarith [(cut_mem i).1,(cut_mem i).2.2.2]) (by positivity)) le_rfl
  have hm := compare_word (x := z) (p := p) (H := H) (by positivity) hδ
    (by simp [z,p,cut_zero hw]) hs he ht
  simpa only [z,cut_last] using hm

end Stability.Pulses.Word
