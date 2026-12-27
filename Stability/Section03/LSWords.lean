import Stability.Section03.LSDivision
import Stability.Section03.LSCommutator

/-! Smooth reversible maps on parameterized states. Germs are represented
by total functions. Only their values near the zero parameter matter. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology ContDiff

abbrev State := ℝ × ℝ
abbrev Arg := ℝ × State
abbrev Map := Arg → State

def Smooth (f : Map) := ∀ x, ContDiffAt ℝ ∞ f (0,x)

def chain (p q : Map) : Map := fun z => q (z.1,p z)

def Back (p q : Map) := ∀ x, ∀ᶠ z in 𝓝 ((0:ℝ),x), chain p q z = z.2

structure Germ where
  run : Map
  undo : Map
  smooth : Smooth run
  smooth' : Smooth undo
  left : Back run undo
  right : Back undo run

theorem Smooth.chain {p q : Map} (h : Smooth p) (k : Smooth q) :
    Smooth (chain p q) := fun x =>
  (k (p (0,x))).comp (f := fun z : Arg => (z.1,p z)) (0,x) (contDiffAt_fst.prodMk (h x))

theorem Back.chain {p q r s : Map} (h : Back p q) (k : Back r s)
    (hp : Smooth p) : Back (chain p r) (chain s q) := by
  intro x
  have ht : Tendsto (fun z : Arg => (z.1,p z)) (𝓝 (0,x)) (𝓝 (0,p (0,x))) :=
    continuousAt_fst.tendsto.prodMk_nhds (hp x).continuousAt.tendsto
  filter_upwards [h x,ht.eventually (k (p (0,x)))] with z hz hk
  simp only [Word.chain] at *
  rwa [hk]

def compose (p q : Germ) : Germ where
  run := chain p.run q.run
  undo := chain q.undo p.undo
  smooth := p.smooth.chain q.smooth
  smooth' := q.smooth'.chain p.smooth'
  left := p.left.chain q.left p.smooth
  right := q.right.chain p.right q.smooth'

def rev (p : Germ) : Germ :=
  ⟨p.undo,p.run,p.smooth',p.smooth,p.right,p.left⟩

def raise (p : Map) (n : ℕ) : Map := fun z => p (z.1^n,z.2)

theorem raise_smooth {p : Map} (h : Smooth p) {n : ℕ} (hn : 0 < n) :
    Smooth (raise p n) := by
  intro x
  have hm : ContDiffAt ℝ ∞ (fun z : Arg => (z.1^n,z.2)) (0,x) := by fun_prop
  refine ContDiffAt.comp _ ?_ hm
  simpa [zero_pow hn.ne'] using h x

theorem raise_back {p q : Map} (h : Back p q) {n : ℕ} (hn : 0 < n) :
    Back (raise p n) (raise q n) := by
  intro x
  have ht : Tendsto (fun z : Arg => (z.1^n,z.2)) (𝓝 (0,x)) (𝓝 (0,x)) := by
    have h' : ContinuousAt (fun z : Arg => (z.1^n,z.2)) (0,x) := by fun_prop
    simpa [zero_pow hn.ne'] using h'.tendsto
  exact ht.eventually (h x)

def power (p : Germ) (n : ℕ) (hn : 0 < n) : Germ :=
  ⟨_,_,raise_smooth p.smooth hn,raise_smooth p.smooth' hn,raise_back p.left hn,
    raise_back p.right hn⟩

structure Lead (p : Germ) (a : ℕ) (V : State → State) : Prop where
  pos : 0 < a
  start : ∀ x, p.run (0,x) = x
  lim : ∀ x, Tendsto (fun ε => (ε^a)⁻¹ • (p.run (ε,x)-x)) (𝓝[≠] 0) (𝓝 (V x))

variable {p q : Germ} {a b : ℕ} {U V : State → State}

theorem Lead.undo (h : Lead p a U) (x : State) : p.undo (0,x) = x := by
  have hh := (p.left x).self_of_nhds
  simpa only [chain,h.start] using hh

theorem Lead.split (h : Lead p a U) :
    ∃ u : Map, Smooth u ∧ (∀ x, u (0,x) = U x) ∧
      ∀ ε x, p.run (ε,x) = step u a ε x := by
  obtain ⟨u,hu,he,hf⟩ := divide (f := fun z : Arg => p.run z - z.2)
    (fun x => (p.smooth x).sub contDiffAt_snd) h.lim
  refine ⟨u,hu,he,fun ε x => ?_⟩
  exact sub_eq_iff_eq_add'.mp (hf (ε,x))

theorem Lead.regular (h : Lead p a U) (x : State) : ContDiffAt ℝ ∞ U x := by
  obtain ⟨u,hu,he,-⟩ := h.split
  have hh : U = fun z => u (0,z) := funext (fun z => (he z).symm)
  rw [hh]
  exact (hu x).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem Lead.power (h : Lead p a U) {n : ℕ} (hn : 0 < n) :
    Lead (power p n hn) (a*n) U := by
  refine ⟨Nat.mul_pos h.pos hn,fun x => ?_, fun x => power_limit (p := fun ε => p.run (ε,x)) (x := x) (a := a) hn (h.lim x)⟩
  simp [Word.power,raise,zero_pow hn.ne',h.start]

theorem Lead.add (h : Lead p a U) (k : Lead q a V) :
    Lead (compose p q) a (U + V) := by
  obtain ⟨u,hu,hu₀,he⟩ := h.split
  obtain ⟨v,hv,hv₀,hf⟩ := k.split
  refine ⟨h.pos,fun x => by simp [compose,chain,h.start,k.start],fun x => ?_⟩
  simpa only [compose,chain,he,hf,hu₀,hv₀,Pi.add_apply] using
    sum_limit h.pos (hu x).continuousAt (hv x).continuousAt

def bracket (U V : State → State) (x : State) :=
  fderiv ℝ V x (U x) - fderiv ℝ U x (V x)

theorem state_slice {u : Map} (hu : Smooth u) (he : ∀ x, u (0,x) = U x) (x w : State) :
    fderiv ℝ u (0,x) (0,w) = fderiv ℝ U x w := by
  have h := ((hu x).differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x))
  have hd := h.fderiv
  simp only [Function.comp_def,he] at hd
  rw [hd]
  rfl

theorem Lead.bracket (h : Lead p a U) (k : Lead q b V) :
    Lead (compose (compose p q) (rev (compose q p))) (a+b) (bracket U V) := by
  obtain ⟨u,hu,hu₀,he⟩ := h.split
  obtain ⟨v,hv,hv₀,hf⟩ := k.split
  refine ⟨Nat.add_pos_left h.pos _,fun x => ?_,fun x => ?_⟩
  · simp [compose,chain,rev,h.start,k.start,h.undo,k.undo]
  have hh := (compose q p).smooth' x
  have h₁ : ∀ y, (compose q p).undo (0,y) = y := by
    simp [compose,chain,h.undo,k.undo]
  have hi : ∀ᶠ ε in 𝓝[≠] (0:ℝ),
      (compose q p).undo (ε, step u a ε (step v b ε x)) = x := by
    have ht : Tendsto (fun ε : ℝ => (ε,x)) (𝓝[≠] 0) (𝓝 (0,x)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually ((compose q p).left x)] with ε hε
    simpa only [compose,chain,he,hf] using hε
  have hlim := commutator_limit h.pos k.pos ((hu x).hasStrictFDerivAt (by simp))
    ((hv x).hasStrictFDerivAt (by simp)) (hh.hasStrictFDerivAt (by simp)) h₁ hi
  rw [state_slice hv hv₀,state_slice hu hu₀,hu₀,hv₀] at hlim
  simpa only [compose,chain,rev,he,hf,Word.bracket] using hlim


theorem Lead.pullback (h : Lead p a U) (q : Germ) (A B : State → State)
    (hA : ∀ ε x, q.run (ε,x) = A x) (hB : ∀ ε x, q.undo (ε,x) = B x)
    (hb : ∀ x, ContDiffAt ℝ ∞ B x) :
    Lead (compose (compose q p) (rev q)) a (fun x => fderiv ℝ B (A x) (U (A x))) := by
  obtain ⟨u,hu,hu₀,he⟩ := h.split
  have hinv (x : State) : B (A x) = x := by
    simpa only [chain,hA,hB] using (q.left x).self_of_nhds
  refine ⟨h.pos,fun x => by simp [compose,chain,rev,h.start,hA,hB,hinv],fun x => ?_⟩
  simpa only [compose,chain,rev,hA,hB,he,hu₀,hinv] using
    pullback_limit h.pos (hu (A x)).continuousAt ((hb (A x)).hasStrictFDerivAt (by simp))

theorem Lead.expansion (h : Lead p a U) :
    ∃ R : Map, Smooth R ∧
      ∀ ε x, p.run (ε,x) = x + ε^a • U x + ε^(a+1) • R (ε,x) := by
  obtain ⟨u,hu,hu₀,he⟩ := h.split
  obtain ⟨R,hR,hR'⟩ := divide_once (f := fun z : Arg => u z - U z.2)
    (fun x => (hu x).sub ((h.regular x).comp (f := Prod.snd) _ contDiffAt_snd))
    (fun x => sub_eq_zero.mpr (hu₀ x))
  refine ⟨R,hR,fun ε x => ?_⟩
  have hh : u (ε,x) - U x = ε • R (ε,x) := hR' _
  rw [he,step,sub_eq_iff_eq_add'.mp hh,smul_add,smul_smul,pow_succ,add_assoc]

end Stability.Pulses.Word
