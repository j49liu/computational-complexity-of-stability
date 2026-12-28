import Stability.AppendixD.Physical.Lift
import Stability.AppendixD.HomogeneousTest

/-! # From successive physical sections to a complete trajectory

The speed need not have a uniform positive lower bound for all time.
First construct every finite sequence of sections. A bound independent
of the number of sections then gives continuation. Finally, the clock
passes each prescribed turn, which suffices for convergence.
-/

noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Real Set Filter Topology Passage Stability.Isolation.Geometry

variable {m : Model} {x : State}

def radius (m : Model) (x : State) (t : ℝ) := X (run m.field x t)
def heightAt (m : Model) (x : State) (t : ℝ) := log (radius m x t)

structure Revolutions (l : Angles m x) (φ : ℝ → ℝ) (h H δ : ℝ) : Prop where
  data : Data m
  positive : 0 < s m.c x
  inside : s m.c x < m.c
  nonneg : 0 ≤ δ
  next : ∀ a, 0 ≤ a → Live m.field x a →
    ∃ b, a < b ∧ Live m.field x b ∧ l.θ b = l.θ a + 2*π
  part : ∀ a b, 0 ≤ a → a ≤ b → Live m.field x b → l.θ b ≤ l.θ a + 2*π →
    heightAt m x b - heightAt m x a ≤ δ
  full : ∀ a b, 0 ≤ a → a ≤ b → Live m.field x b → l.θ b = l.θ a + 2*π →
    HomTurn h H (φ a) (φ b) (heightAt m x a) (heightAt m x b)

variable {l : Angles m x} {φ : ℝ → ℝ} {h H δ : ℝ}

def SectionsAt (l : Angles m x) (t : ℕ → ℝ) :=
  t 0 = 0 ∧ ∀ i, 0 ≤ t i ∧ Live m.field x (t i) ∧ l.θ (t i) = l.θ 0 + i*(2*π)

namespace Revolutions
variable (r : Revolutions l φ h H δ)
include r

theorem steps : ∃ t, SectionsAt l t := by
  have hex (i : ℕ) : ∃ u, 0 ≤ u ∧ Live m.field x u ∧ l.θ u = l.θ 0 + i*(2*π) := by
    induction i with
    | zero => exact ⟨0,le_rfl,r.data.initial x,by simp⟩
    | succ i ih =>
      obtain ⟨a,ha,hl,he⟩ := ih
      obtain ⟨b,hb,hb',he'⟩ := r.next a ha hl
      exact ⟨b,ha.trans hb.le,hb',by rw [he',he,Nat.cast_succ]; ring⟩
  choose t ht using hex
  refine ⟨t,?_,ht⟩
  obtain ⟨h₀,hl,he⟩ := ht 0
  have hm := l.strict r.data r.positive r.inside le_rfl hl
  exact hm.injOn (right_mem_Icc.mpr h₀) (left_mem_Icc.mpr h₀) (by simpa using he)

theorem order {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : Live m.field x a)
    (hθ : l.θ a ≤ l.θ b) : a ≤ b := by
  by_contra! h
  exact hθ.not_gt (l.strict r.data r.positive r.inside le_rfl hl
    ⟨hb,h.le⟩ (right_mem_Icc.mpr ha) h)

theorem turns {t : ℕ → ℝ} (ht : SectionsAt l t) (i : ℕ) :
    HomTurn h H (φ (t i)) (φ (t (i+1))) (heightAt m x (t i)) (heightAt m x (t (i+1))) := by
  obtain ⟨ha,hl,he⟩ := ht.2 i
  obtain ⟨hb,hb',he'⟩ := ht.2 (i+1)
  have hh : l.θ (t (i+1)) = l.θ (t i) + 2*π := by rw [he',he,Nat.cast_succ]; ring
  exact r.full _ _ ha (r.order ha hb hl (by linarith [pi_pos])) hb' hh

def count (l : Angles m x) (u : ℝ) := ⌊(l.θ u - l.θ 0)/(2*π)⌋₊

theorem partial_gain {t : ℕ → ℝ} (ht : SectionsAt l t) {u : ℝ} (hu : 0 ≤ u)
    (hl : Live m.field x u) :
    heightAt m x u ≤ heightAt m x (t (count l u)) + δ := by
  have hm := (l.strict r.data r.positive r.inside le_rfl hl).monotoneOn
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hp : 0 < 2*π := by positivity
  have hn : 0 ≤ (l.θ u-l.θ 0)/(2*π) := div_nonneg (sub_nonneg.mpr hm) hp.le
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le hn)
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((l.θ u-l.θ 0)/(2*π)))
  obtain ⟨ha,hb,hc⟩ := ht.2 (count l u)
  change ↑(count l u) * (2*π) ≤ _ at h₁
  change _ < (↑(count l u)+1) * (2*π) at h₂
  have hv := r.order ha hu hb (by linarith)
  linarith [r.part _ _ ha hv hl (by linarith)]

theorem all_live (u : ℝ) (hu : 0 ≤ u) : Live m.field x u := by
  obtain ⟨t,ht⟩ := r.steps
  have hH := (r.turns ht 0).factor
  have hh := (r.turns ht 0).scale
  let K := heightAt m x 0 + 1024/H + δ
  apply (evolution_lip r.data.lip m.field_zero).continuation x (√(exp K)) _ u hu
  intro a ha hl
  have hg := hom_segment (p := φ ∘ t) (y := heightAt m x ∘ t) (h := h) (m := count l a)
    hH (fun i _ => r.turns ht i)
  simp only [Function.comp_apply,ht.1] at hg
  have hy : heightAt m x a ≤ K := by
    unfold K
    linarith [r.partial_gain ht ha hl,show 0 ≤ (count l a : ℝ)*(h/4) by positivity]
  apply le_sqrt_of_sq_le
  change ‖run _ _ _‖^2 ≤ _
  exact (norm_sq _).trans ((log_le_iff_le_exp (X_pos (r.data.ne_zero r.inside ha hl))).mp hy)

theorem counts : Tendsto (count l) atTop atTop := by
  obtain ⟨t,ht⟩ := r.steps
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (t n)] with u hu
  obtain ⟨ha,_,he⟩ := ht.2 n
  have hb := ha.trans hu
  have hm := (l.strict r.data r.positive r.inside le_rfl (r.all_live u hb)).monotoneOn
    ⟨ha,hu⟩ (right_mem_Icc.mpr hb) hu
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity : 0 < 2*π)]
  linarith

theorem solution : ODE.Solves m.field x (run m.field x) :=
  (realizes_lip r.data.lip m.field_zero).solve x r.all_live

theorem trace : Trace (run m.field x) H δ := by
  obtain ⟨t,ht⟩ := r.steps
  refine ⟨(r.turns ht 0).factor,fun u hu => X_pos (r.data.ne_zero r.inside hu (r.all_live u hu)),
    φ ∘ t,heightAt m x ∘ t,h,count l,r.turns ht,r.counts,?_,
    fun u hu => r.partial_gain ht hu (r.all_live u hu)⟩
  simp only [Function.comp_apply,ht.1,heightAt,radius]
  exact le_add_of_nonneg_right r.nonneg

end Revolutions
end Stability.Isolation.Physical
