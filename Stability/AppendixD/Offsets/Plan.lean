import Stability.AppendixD.Offsets.Positive

/-! A fixed number of positive and negative arcs for the whole input
family. The negative arcs carry complete groups of four quarter turns. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real Clock Entry Arithmetic

private def repeats : ℕ → List Entry
  | 0 => []
  | n+1 => padding ++ repeats n

private theorem four_repeats (n : ℕ) : (repeats n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeats,List.length_append,ih,show padding.length = 4 by rfl]; omega

private theorem repeats_zero (n e : ℕ) (s y k : ℝ) (hk : k = 1 ∨ k = 2) :
    harmonics k ((repeats n).map (fun d => y + d.f e s)) = 0 := by
  induction n with
  | zero => simp [repeats,harmonics]
  | succ n ih =>
    rw [repeats,List.map_append,harmonics_append,ih,add_zero]
    have h : padding.map (fun d => y + d.f e s) = quarters y := by
      simp [padding,quarters,add_assoc]
    rw [h]
    exact quarters_cancel hk _

theorem negatives (m : ℕ) (hm : 4 ∣ m) :
    ∃ D : Fin m → Entry, ∀ e s y k, k = 1 ∨ k = 2 →
      harmonics k (List.ofFn (fun i => y+(D i).f e s)) = 0 := by
  obtain ⟨n,rfl⟩ := hm
  rw [← four_repeats n]
  refine ⟨(repeats n).get,fun e s y k hk => ?_⟩
  have h := congrArg (List.map (fun d : Entry => y + d.f e s)) (List.ofFn_get (repeats n))
  rw [List.map_ofFn] at h
  exact (congrArg (harmonics k) h).trans (repeats_zero n e s y k hk)

structure Plan (f g : Test) where
  L : ℕ
  hL : 1 ≤ L
  c : ℕ → ℕ
  m : ℕ
  pos : 0 < m
  posArc : Fin m → Entry
  negArc : Fin m → Entry
  blocks : Blocks L c (signal f) (signal g) (List.ofFn posArc)
  cancel : ∀ e s y k, k = 1 ∨ k = 2 →
    harmonics k (List.ofFn (fun i => y+(negArc i).f e s)) = 0

variable {f g : Test}

theorem of_spectral (hf : Spectral f) (hg : Spectral g) :
    Nonempty (Plan (pull f) (pull g)) := by
  obtain ⟨L,c,l,hL,hl,h⟩ := positive_spectral hf hg
  obtain ⟨D,hD⟩ := negatives _ h.length
  exact ⟨⟨L,hL,c,l.length,hl,l.get,D,by rwa [List.ofFn_get],hD⟩⟩

/-- The two signal pairs in the general and homogeneous constructions. -/
theorem plans {B G : Test} (h : Tests B G) :
    Nonempty (Plan (fun _ _ => 1) (fun e s => G e s⁻¹)) ∧
    Nonempty (Plan (fun e s => s+B e s⁻¹) (fun _ _ => -1)) := by
  refine ⟨of_spectral .one h.specG,?_⟩
  have h₁ := of_spectral (Spectral.invTime.add h.specB) Spectral.one.neg
  unfold pull at h₁
  simpa only [inv_inv] using h₁

namespace Plan
variable (p : Plan f g)

instance : NeZero p.m := ⟨p.pos.ne'⟩

def A (e : ℕ) (s : ℝ) (i : Fin p.m) := (p.posArc i).f e s

theorem four : 4 ∣ p.m := by simpa using p.blocks.length

theorem c_prim : Primrec p.c := p.blocks.prim

theorem harmonic₁ (e : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s^p.L * |f e s| ≤ p.c e ∧
    ‖harmonics 1 (List.ofFn (p.A e s)) - (↑(8*π*s^M p.L):ℂ) * f e s‖ ≤
      p.c e*s^(M p.L+4) := by
  unfold A
  simpa only [signal,Complex.norm_real,Real.norm_eq_abs,read,List.map_ofFn,
    Function.comp_def] using p.blocks.h₁ e s hs hs'

theorem harmonic₂ (e : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s^p.L * |g e s| ≤ p.c e ∧
    ‖harmonics 2 (List.ofFn (p.A e s)) - (↑(8*π*s^M p.L):ℂ) * g e s‖ ≤
      p.c e*s^(M p.L+4) := by
  unfold A
  simpa only [signal,Complex.norm_real,Real.norm_eq_abs,read,List.map_ofFn,
    Function.comp_def] using p.blocks.h₂ e s hs hs'

end Plan
end Stability.Isolation.Offsets
