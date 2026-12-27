import Stability.Section06.PeriodPullback

/-! # Regularity of the chart rows across both cuts -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Extension

variable {K : Set U} {F dF : U → Z}

structure Valid (K : Set U) (F : U → Z) : Prop where
  reg : ∀ i, Regular K (fun x => F x i)
  curves : ∀ x ∈ K, OnCurves (F x)
  surface : ∀ x ∈ K, F x ∈ Surface

theorem Valid.smooth (h : Valid K F) {x : U} (hx : x ∈ K) :
    ContDiffAt ℝ 1 F x :=
  contDiffAt_pi.mpr fun i => (h.reg i).smooth hx

theorem Valid.gradient (h : Valid K F) (i : Fin 3) (j : Output) :
    Regular K (fun x => fderiv ℝ F x (Pi.single i 1) j) :=
  Regular.vector_partial h.reg j i

structure RegularLaw (K : Set U) (T : U → Law) : Prop where
  a : Regular K (fun x => (T x).a)
  b : Regular K (fun x => (T x).b)
  c : Regular K (fun x => (T x).c)
  p : Regular K (fun x => (T x).p)
  q : Regular K (fun x => (T x).q)

private theorem regular_force (h : Valid K F) (hd : ∀ j, Regular K (fun x => dF x j))
    (i j : Output) {k : U → ℝ} (hk : Regular K k)
    (hc : ∀ x ∈ K, curve (F x .angle) (F x .base) (F x j) (k x))
    (hh : Regular K (fun x => H (F x .angle) (F x .base) (dF x .angle) (dF x .base)))
    (hb : Regular K (fun x => beta (F x .angle) (F x .base) (dF x .angle) (dF x .base))) :
    Regular K (fun x => force (F x) (dF x) i j (k x)) ∧
    Regular K (fun x => force₂ (F x) (dF x) i j (k x)) := by
  have hn : Regular K (fun x => A (k x) (F x .base)) :=
    Regular.one.sub ((Regular.two.mul hk).mul (h.reg .base))
  have hp : Regular K (fun x => force (F x) (dF x) i j (k x)) :=
    ((((h.reg i).mul (hd j)).sub ((Regular.four.mul (h.reg j)).mul (hd i))).sub
      (((h.reg i).mul (h.reg j)).mul hh)).div hn
      (fun x hx => A_ne (hc x hx) (h.surface x hx))
  exact ⟨hp,((hk.mul ((h.reg .angle).pow 3)).mul hp).add
    ((((h.reg i).mul ((h.reg .angle).pow 2)).mul (h.reg j)).mul hb)⟩

theorem Valid.regular_law (h : Valid K F) (hd : ∀ j, Regular K (fun x => dF x j)) :
    RegularLaw K (fun x => law (F x) (dF x)) := by
  have hv := h.reg .base
  have hu := h.reg .angle
  have hΔ := (hv.pow 2).add (hu.pow 4)
  have hn (x) (hx : x ∈ K) : F x .base ^ 2 + F x .angle ^ 4 ≠ 0 :=
    (show 0 < F x .base ^ 2 + F x .angle ^ 4 from h.surface x hx).ne'
  have hh : Regular K (fun x => H (F x .angle) (F x .base) (dF x .angle) (dF x .base)) :=
    ((hv.mul (hd .base)).add ((Regular.two.mul (hu.pow 3)).mul (hd .angle))).div hΔ hn
  have hb : Regular K (fun x => beta (F x .angle) (F x .base) (dF x .angle) (dF x .base)) :=
    ((hv.mul (hd .angle)).sub ((hu.mul (hd .base)).div Regular.two
      (fun _ _ => by norm_num))).div hΔ hn
  obtain ⟨hp,hq⟩ := regular_force h hd .radius₁ .ordinate₁ ((h.reg .radius₁).pow 4)
    (fun x hx => (h.curves x hx).1) hh hb
  obtain ⟨hp',hq'⟩ := regular_force h hd .radius₂ .ordinate₂
    (((h.reg .radius₂).pow 4).div Regular.four (fun _ _ => by norm_num))
    (fun x hx => (h.curves x hx).2) hh hb
  exact ⟨hh.neg.div Regular.four (fun _ _ => by norm_num),hb,
    ((hu.pow 2).div Regular.four (fun _ _ => by norm_num)).mul hb,hp.add hp',hq.add hq'⟩

theorem Valid.regular_rows (h : Valid K F) (X Y : Poly) (i : Fin 3) :
    Regular K (fun x => row (omega₁ (state F (read X) (read Y) x)) i) ∧
    Regular K (fun x => row (omega₂ (state F (read X) (read Y) x)) i) := by
  have ht := h.regular_law (dF := fun x => fderiv ℝ F x (Pi.single i 1)) (h.gradient i)
  have hx := Regular.poly (K := K) X
  have hy := Regular.poly (K := K) Y
  exact ⟨(hx.partial i).sub (((ht.a.mul hx).add (ht.b.mul hy)).add ht.p),
    (hy.partial i).sub (((ht.c.mul hx).sub (ht.a.mul hy)).add ht.q)⟩

end Stability.Period.Routing.Chart
