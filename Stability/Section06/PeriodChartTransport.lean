import Stability.Section06.PeriodChartRealization
import Stability.Section05.PeriodInvariant

/-! # Exact recovered codes on a polynomial trajectory

Pull back the two rational forms by the actual trajectory. In a tube,
append that pullback to the initial prefix. If the resulting path
deforms to the terminal prefix, the recovered codes agree. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Filter Topology
open Pull (Param)
open Pull.Param (travel Deform)

def param (F : U → Z) : Param U :=
  ⟨fun x => F x .angle,fun x => F x .base,fun x => F x .radius₁,
    fun x => F x .ordinate₁,fun x => F x .radius₂,fun x => F x .ordinate₂⟩

theorem Valid.param_valid {K : Set U} {F : U → Z} (h : Valid K F) {x : U} (hx : x ∈ K) :
    (param F).Valid 1 x := by
  have hf := contDiffAt_pi.mp (h.smooth hx)
  exact ⟨hf _,hf _,hf _,hf _,hf _,hf _,h.surface x hx,
    by simpa only [param,Pull.k,div_one] using (h.curves x hx).1,(h.curves x hx).2⟩

theorem param_law {F : U → Z} {x : U} (hf : DifferentiableAt ℝ F x) (v : U) :
    (param F).law v x = law (F x) (fderiv ℝ F x v) := by
  have hd (i : Output) : Pull.D v (fun x => F x i) x = fderiv ℝ F x v i := by
    unfold Pull.D
    rw [fderiv_pi (differentiableAt_pi.mp hf)]
    rfl
  simp only [param,Pull.Param.law,Pull.a,Pull.h,Pull.b,Pull.m,Pull.P,Pull.Q,Pull.k,
    law,force,force₂,div_one,hd,neg_one_mul]
  congr 1
  ring

namespace Realized
variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    (n : Realized d K T L) {γ : ℝ → U} {x : U}

def trace (γ : ℝ → U) := (param n.F).comp γ
def response (x : U) := (read n.X x,read n.Y x)

theorem trace_path (hx : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (hs : ∀ t ∈ Law.segment, ContDiffAt ℝ 1 γ t) : (n.trace γ).path :=
  fun t ht => (n.clear.valid.param_valid (hx t ht)).comp (hs t ht)

theorem trace_law {t : ℝ} (hx : γ t ∈ n.V) (hs : DifferentiableAt ℝ γ t) :
    (n.trace γ).law 1 t = along n.F γ t := by
  have hf := (n.clear.valid.smooth hx).differentiableAt one_ne_zero
  rw [trace,Pull.Param.law_comp (n.clear.valid.param_valid hx) hs.hasDerivAt,
    param_law hf,along,(hf.hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt).deriv]
  rfl

theorem travel_trace (hx : ∀ t ∈ Law.segment, γ t ∈ n.V) (c : ℝ → ℝ)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t) :
    travel [n.trace γ] (n.response (γ 0)) (n.response (γ 1)) := by
  rw [Pull.Param.travel_cons]
  refine ⟨_,?_,rfl⟩
  rw [Pull.congr_carries (S:=along n.F γ) (fun t ht =>
    n.trace_law (hx _ ht) (hγ t ht).differentiableAt)]
  exact ⟨_,_,rfl,rfl,n.transport hx c hγ⟩

/-- A recovered code is specified by an ordinary path transport
equation. No inverse endpoint map has to be chosen. -/
def Reads (a : Actions) (P : List (Param ℝ)) (x : U) (u : ℝ × ℝ) :=
  travel P (a.code u.1 u.2) (n.response x)

theorem reads_iff {P : List (Param ℝ)} (h : ∀ p ∈ P, p.path) (a : Actions) (x : U) :
    ∃ u, ∀ v, n.Reads a P x v ↔ v = u := by
  obtain ⟨B,_,hb⟩ := Pull.Param.piecewise_affine P h
  refine ⟨a.decode (B.undo (n.response x)),fun v => ?_⟩
  rw [Reads,travel,hb]
  constructor
  · intro e
    rw [e,B.left _,a.decode_code]
  · rintro rfl
    rw [a.code_decode,B.right _]

theorem conserved {a : Actions} {P Q : List (Param ℝ)} {u v : ℝ × ℝ}
    (hx : ∀ t ∈ Law.segment, γ t ∈ n.V) (c : ℝ → ℝ)
    (hγ : ∀ t ∈ Law.segment, HasDerivAt γ (c t • eval n.G (γ t)) t)
    (hq : ∀ p ∈ Q, p.path)
    (hd : Deform (P ++ [n.trace γ]) Q)
    (hu : n.Reads a P (γ 0) u) (hv : n.Reads a Q (γ 1) v) : u = v := by
  have hh : n.Reads a Q (γ 1) u := (hd.invariant _ _).mp
    ((Pull.Param.travel_append _ _ _ _).mpr ⟨_,hu,n.travel_trace hx c hγ⟩)
  obtain ⟨_,he⟩ := n.reads_iff hq a (γ 1)
  exact ((he _).mp hh).trans ((he _).mp hv).symm

end Realized
end Stability.Period.Routing.Chart
