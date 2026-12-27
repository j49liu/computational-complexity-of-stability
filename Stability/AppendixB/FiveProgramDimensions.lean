import Stability.AppendixB.FiveProgramPad

/-! # From the five-dimensional flow to all higher Taylor dimensions

The only dynamical inputs to the reduction are forward existence and
the equivalence between LS and finiteness of every row. -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Euler Scalar Rates

def Forward {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E) :=
  ∀ x, ∃ γ, ODE.Solves F x γ

variable {k n : ℕ}

namespace Family

variable (f : Family k n)

def program : Power.Program n where
  coeff e r v := f.c e r = v
  cutoff _ R d N := f.N R d = N
  coeff_re := (Primrec.eq.comp
    (f.cp.comp .fst (Primrec.fst.comp .snd))
    (Primrec.snd.comp .snd)).computablePred.to_re
  cutoff_re := (Primrec.eq.comp
    (f.np.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.snd.comp .snd)))
    (Primrec.snd.comp (Primrec.snd.comp .snd))).computablePred.to_re

theorem name (e : ℕ) :
    ExactName f.program e (fun r => Power.read (f.c e r)) (f.F e) := by
  refine ⟨f.hs e,fun _ => ⟨_,rfl⟩,fun _ _ h => congrArg Power.read (Eq.symm h),
    fun _ _ _ => ⟨_,rfl⟩,?_⟩
  intro R d _ N h
  exact h ▸ f.ht e R d

theorem compile : ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e, Accepts (g e) (f.F e) := by
  obtain ⟨g,hg,h⟩ := Power.index f.program
  exact ⟨g,hg,fun e => ⟨f.hz e,_,h _ _ _ (f.name e)⟩⟩

theorem common (e e' j : ℕ) (hj : j ≤ k) :
    iteratedFDeriv ℝ j (f.F e) 0 = iteratedFDeriv ℝ j (f.F e') 0 :=
  Average.derivatives_agree (f.name e) (f.name e') (fun r hr => f.hc _ _ r (hr.trans_le hj))

theorem ls (e : ℕ) : ODE.LS (f.pad.F e) ↔ ODE.LS (f.F e) :=
  FivePad.ls (f.F e)

theorem forward (e : ℕ) (h : Forward (f.F e)) : Forward (f.pad.F e) :=
  FivePad.complete h

end Family

theorem dimensions (k n : ℕ) (hn : 3 ≤ n) :
    ∃ f : Family k n, ∀ e, (ODE.LS (f.F e) ↔ ODE.LS (field k e)) ∧
      (Forward (field k e) → Forward (f.F e)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨five k,fun e => ⟨(Cube.conjugate_ls (conjugate k e)).symm,?_⟩⟩
    intro h x
    obtain ⟨γ,hγ⟩ := h (chart.symm x)
    exact ⟨_,by simpa only [chart.apply_symm_apply] using!
      PowerPadding.change_coordinates (conjugate k e) hγ⟩
  | succ n _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨f.pad,fun e => ⟨(f.ls e).trans (hf e).1,fun h => f.forward e ((hf e).2 h)⟩⟩

/-- The entire Taylor names in the reduction have a single prescribed
jet and forward solutions from all points. -/
def FixedJet (k : ℕ) (G : Space n → Space n) (i : ℕ) :=
  ∃ F : Space n → Space n, Accepts i F ∧ Forward F ∧
    ∀ j ≤ k, iteratedFDeriv ℝ j F 0 = iteratedFDeriv ℝ j G 0

theorem reduction (k n : ℕ) (hn : 3 ≤ n)
    (sol : ∀ e, Forward (field k e))
    (ls : ∀ e, ODE.LS (field k e) ↔ FiniteRows e) :
    ∃ G : Space n → Space n, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      FixedJet k G (g e) ∧ (Taylor.Holds (n := n) ODE.LS (g e) ↔ FiniteRows e) := by
  obtain ⟨f,hf⟩ := dimensions k n hn
  obtain ⟨g,hg,ha⟩ := f.compile
  exact ⟨f.F 0,g,hg,fun e =>
    ⟨⟨f.F e,ha e,(hf e).2 (sol e),f.common e 0⟩,
      (Taylor.holds_iff (ha e) ODE.LS).trans ((hf e).1.trans (ls e))⟩⟩

theorem classifications (k n : ℕ) (hn : 3 ≤ n)
    (sol : ∀ e, Forward (field k e))
    (ls : ∀ e, ODE.LS (field k e) ↔ FiniteRows e) :
    (∃ G : Space n → Space n, CompleteOn PiThree (FixedJet k G)
      (Taylor.Holds (n := n) ODE.LS)) ∧
    CompleteOn PiThree (Domain n) (Taylor.Holds (n := n) ODE.LS) := by
  obtain ⟨G,g,hg,ha⟩ := reduction k n hn sol ls
  have incl (i : ℕ) (hi : FixedJet k G i) : Domain n i := by
    obtain ⟨F,h,_⟩ := hi
    exact ⟨F,h⟩
  have hard : Hard PiThree (FixedJet k G) (Taylor.Holds (n := n) ODE.LS) := by
    intro P hP
    obtain ⟨u,hu,h⟩ := finiteRows_complete.2 P hP
    exact ⟨g ∘ u,hg.to_comp.comp hu,fun e =>
      ⟨(ha _).1,(h e).trans (ha _).2.symm⟩⟩
  obtain ⟨U,hU,h⟩ := (Taylor.upper n).1
  refine ⟨⟨G,⟨U,hU,fun e he => h e (incl e he)⟩,hard⟩,(Taylor.upper n).1,?_⟩
  intro P hP
  obtain ⟨u,hu,h⟩ := hard P hP
  exact ⟨u,hu,fun e => ⟨incl _ (h e).1,(h e).2⟩⟩


open Filter Topology

/-- In dimension five every point on the output axis is stationary.
This also directly precludes a locally attractive origin. -/
theorem not_las (k e : ℕ) : ¬ ODE.LAS (oscillator k e) := by
  rw [← Cube.conjugate_las (conjugate k e)]
  rintro ⟨_,δ,hδ,h⟩
  let x : (ℂ × ℂ) × ℝ := ((0,0),δ/2)
  have hx : ‖x‖ < δ := by
    simp only [x,Prod.norm_def,norm_zero,max_self,max_lt_iff,Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    exact ⟨hδ,half_lt_self hδ⟩
  have hz : field k e x = 0 := by simp [x,field,output]
  have hc : ODE.Solves (field k e) x (fun _ => x) :=
    ⟨rfl,fun t _ => by simpa [hz] using hasDerivWithinAt_const t (Set.Ici 0) x⟩
  obtain ⟨γ,hγ,ht⟩ := h x hx
  have hu : Tendsto (fun _ : ℝ => x) atTop (𝓝 0) :=
    ht.congr' ((eventually_ge_atTop _).mono fun _ ha =>
      hγ.unique hc (locally_lipschitz k e) ha)
  exact (half_pos hδ).ne' (congrArg Prod.snd
    (tendsto_nhds_unique tendsto_const_nhds hu))

end Stability.Five.Program
