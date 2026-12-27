import Stability.Section09.ProductSmooth

/-! # Eliminating an auxiliary square root in a polynomial expression -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

theorem Form.split_root {f : Cap ι → ℝ} (h : Form f) {V : Vec ι → ℝ} (hv : Form V) :
    ∃ a b : Vec ι → ℝ, Form a ∧ Form b ∧
      ∀ (r : ℝ) x, r^2 = V x → f (cap r x) = a x + r*b x := by
  induction h with
  | rat c => exact ⟨_,_,Form.rat c,Form.zero,fun r x _ => by simp⟩
  | var i =>
    cases i with
    | none => exact ⟨_,_,Form.zero,Form.one,fun r x _ => by simp⟩
    | some i => exact ⟨_,_,Form.var i,Form.zero,fun r x _ => by simp [cap]⟩
  | add _ _ h k =>
    obtain ⟨a,b,ha,hb,he⟩ := h
    obtain ⟨p,q,hp,hq,hf⟩ := k
    refine ⟨_,_,ha.add hp,hb.add hq,fun r x hx => ?_⟩
    simp only [he _ _ hx,hf _ _ hx]
    ring
  | mul _ _ h k =>
    obtain ⟨a,b,ha,hb,he⟩ := h
    obtain ⟨p,q,hp,hq,hf⟩ := k
    refine ⟨_,_,(ha.mul hp).add (hv.mul (hb.mul hq)),
      (ha.mul hq).add (hb.mul hp),fun r x hx => ?_⟩
    simp only [he _ _ hx,hf _ _ hx,← hx]
    ring

theorem Form.eliminate {f : Cap ι → ℝ} (h : Form f) {V : Vec ι → ℝ} (hv : Form V)
    (hn : ∀ x, 0 ≤ V x) (he : ∀ r x, f (cap (-r) x) = f (cap r x)) :
    Form (fun x => f (cap (Real.sqrt (V x)) x)) := by
  obtain ⟨a,b,ha,_,hp⟩ := h.split_root hv
  apply ha.change
  intro x
  have hs := Real.sq_sqrt (hn x)
  have hm := hp (-Real.sqrt (V x)) x (by rwa [neg_sq])
  rw [he] at hm
  linarith [hp _ x hs]

theorem VForm.eliminate {f : Cap ι → Vec κ} (h : VForm f) {V : Vec ι → ℝ} (hv : Form V)
    (hn : ∀ x, 0 ≤ V x) (he : ∀ r x, f (cap (-r) x) = f (cap r x)) :
    VForm (fun x => f (cap (Real.sqrt (V x)) x)) :=
  fun i => (h i).eliminate hv hn (fun r x => congrFun (he r x) i)

def extended (d : ℕ) (f : ℝ → ℝ → Vec ι → Vec κ) (r e b : ℝ) (x : Vec ι) :=
  r^d • f e b (r⁻¹ • x)

def OddField (f : ℝ → ℝ → Vec ι → Vec κ) := ∀ e b v, f e b (-v) = -f e b v

theorem extended_neg {d : ℕ} {f : ℝ → ℝ → Vec ι → Vec κ}
    (hd : Odd d) (hf : OddField f) (r e b : ℝ) (x : Vec ι) :
    extended d f (-r) e b x = extended d f r e b x := by
  rw [extended,extended,hd.neg_pow,inv_neg,neg_smul,neg_smul,hf,smul_neg,neg_neg]

theorem extended_form {d : ℕ} {f : ℝ → ℝ → Vec ι → Vec κ}
    (hd : Odd d) (hf : OddField f) (hp : VClear (withInputs f) d)
    {V : Vec ι → ℝ} (hv : Form V) (hn : ∀ x, 0 ≤ V x) :
    VForm (withInputs (fun e b x => extended d f (Real.sqrt (V x)) e b x)) := by
  let g := fun u : Cap (Inputs ι) =>
    extended d f (u none) (body u none) (body (body u) none) (body (body (body u)))
  have hg : VForm g := by
    have hh := Form.var (ι := Option (Inputs ι)) none
    exact hp.use (y := fun u => cap (body u none) (cap (body (body u) none)
      ((u none)⁻¹ • body (body (body u))))) hh
      (clear_cap hh (Form.var (some none)) (clear_cap hh (Form.var (some (some none)))
        (clear_ratio hh VForm.id.drop.drop.drop)))
  exact hg.eliminate (hv.comp VForm.id.drop.drop) (fun _ => hn _) (fun r x =>
    extended_neg hd hf r _ _ _)

end Stability.Reward
