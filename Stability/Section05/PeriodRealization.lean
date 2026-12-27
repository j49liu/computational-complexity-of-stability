import Stability.Section05.PeriodBased

/-! # Exact period words as smooth geometric loops

All three loops now use the same affine pullback, including the
parts of the ovals through r = 0. Their phases are chosen separately
so they start at the same pair of negative ordinates. -/
noncomputable section
namespace Stability.Period.Pull
open Real Branch

namespace Oval

def width := √2/2

theorem width_pos : 0 < width := by unfold width; positivity

theorem width_four : 4*width^4 = 1 := by
  unfold width
  rw [div_pow,Stability.Period.Oval.scales.2]
  norm_num

theorem scale : √2*width = 1 := by
  rw [width,← mul_div_assoc,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem ratio {c d x : ℝ} (h : Small c x) (hd : 4*d^4 = c) : |x/d| < 1 := by
  have hn : d ≠ 0 := by
    intro he
    have hh := h.pos
    rw [he] at hd
    simp at hd
    linarith
  have he : |x/d|^4 = 4*(x^4/c) := by
    rw [(show Even 4 by decide).pow_abs,div_pow,← hd]
    field_simp
  by_contra! h'
  have hh := one_le_pow₀ h' (n := 4)
  linarith [h.size]

theorem ends {d c x : ℝ} (hd : d ≠ 0) (hc : 4*d^4 = c) (h : Small c x) :
    ∃ s, r d s = x ∧ y s = Pull.height c x ∧
      r d (1+s) = x ∧ y (1+s) = Pull.height c x ∧ curve 0 1 (Pull.height c x) (x^4/c) := by
  obtain ⟨s,hr,hy⟩ := branch hd hc x (ratio h hc)
  have he := equation hd hc s
  rw [hr,hy] at he
  exact ⟨s,hr,hy,by simpa [r,add_comm (1:ℝ),(sc s).1] using hr,
    by simpa [Pull.height,y,L,add_comm (1:ℝ),(sc s).1,(sc s).2] using hy,he⟩

theorem based {x z : ℝ} (hx : Small 1 x) (hz : Small 4 z) :
    ∃ l r : Param ℝ, l.Based x z ∧ r.Based x z ∧
      (∀ u v, Law.Carries (l.law 1) u v ↔ v = (u.1+width*period,u.2)) ∧
      (∀ u v, Law.Carries (r.law 1) u v ↔ v = (u.1+period,u.2)) := by
  obtain ⟨s,a,b,c,d,e⟩ := ends width_pos.ne' width_four hx
  have hh : 4*(1:ℝ)^4 = 4 := by norm_num
  obtain ⟨t,f,g,i,j,k⟩ := ends one_ne_zero hh hz
  refine ⟨left width s z (Pull.height 4 z),right 1 t x (Pull.height 1 x),
    ⟨left_path width_pos.ne' width_four _ _ _ k,?_,?_⟩,
    ⟨right_path one_ne_zero hh _ _ _ e,?_,?_⟩,?_,?_⟩
  · simp [Param.atRef,left,a,b]
  · simp [Param.atRef,left,c,d]
  · simp [Param.atRef,right,f,g]
  · simp [Param.atRef,right,i,j]
  · intro u v
    rw [left_law width_pos.ne' width_four,shift]
  intro u v
  rw [right_law one_ne_zero hh,shift,one_mul]

end Oval

/-- Agreement with the six oriented generators on every real input. -/
structure System (x y : ℝ) where
  actions : Actions
  paths : Loop → Param ℝ
  based : ∀ j, (paths j).Based x y
  realizes : ∀ j u v, Law.Carries ((paths j).law 1) u v ↔ v = actions.step u j

namespace System
open Loop

private theorem inverse (a : Actions) (u v : ℝ × ℝ) :
    u = a.step v .base ↔ v = a.step u .back := by
  constructor <;> intro h <;> rw [h] <;> apply Prod.ext <;> simp only [Actions.step]
  · linear_combination (v.1-a.P)*a.hbc
  · linear_combination v.2*a.hbc
  · linear_combination (u.1-a.P)*a.hbc
  · linear_combination u.2*a.hbc

theorem exists_system {x y : ℝ} (hx : Small 1 x) (hy : Small 4 y) : Nonempty (System x y) := by
  obtain ⟨f,g,j,h,hf⟩ := real_loop_exists
  obtain ⟨hf',hh,hjg,hj,hg⟩ := hf.dilation
  obtain ⟨l,r,hl,hr,el,er⟩ := Oval.based hx hy
  let a : Actions := ⟨center x y,Oval.width*Oval.period,j 1,g 1,
    mul_pos Oval.width_pos Oval.positive,hg,hjg⟩
  have hb := Circle.based hx hy
  let γ : Loop → Param ℝ
    | base => Circle.path x y
    | back => (Circle.path x y).reverse
    | first => l
    | unfirst => l.reverse
    | second => r
    | unsecond => r.reverse
  have eb (u v) : Law.Carries ((Circle.path x y).law 1) u v ↔ v = a.step u .base := by
    rw [Circle.law hx hy,Branch.transport hx hy hf,hf',hh]
    rfl
  have sc : √2*a.p = Oval.period := by
    change √2*(Oval.width*Oval.period) = _
    rw [← mul_assoc,Oval.scale,one_mul]
  refine ⟨a,γ,?_,?_⟩
  · intro k
    cases k
    · exact hb
    · exact hb.reverse
    · exact hl
    · exact hl.reverse
    · exact hr
    · exact hr.reverse
  intro k u v
  cases k <;> simp only [γ]
  · exact eb u v
  · rw [Param.reverse_iff hb,eb,inverse]
  · exact el u v
  · rw [Param.reverse_iff hl,el,Actions.step]
    simp only [a,Prod.ext_iff]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,h₂.symm⟩
  · rw [er,Actions.step,sc]
  rw [Param.reverse_iff hr,er,Actions.step,sc]
  simp only [Prod.ext_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,h₂.symm⟩

variable {x y : ℝ} (s : System x y)

theorem run (L : List Loop) (u v : ℝ × ℝ) :
    Param.travel (L.map s.paths) u v ↔ v = s.actions.run L u := by
  induction L generalizing u with
  | nil => rfl
  | cons j L ih =>
    rw [List.map_cons,Param.travel_cons]
    simp only [s.realizes,ih,exists_eq_left,Actions.run,List.foldl_cons]

theorem deformed (L : List Loop) {K : List (Param ℝ)} (h : Param.Deform (L.map s.paths) K)
    (u v : ℝ × ℝ) : Param.travel K u v ↔ v = s.actions.run L u :=
  (h.invariant u v).symm.trans (s.run L u v)

theorem dilation (l r : ℝ) (v : ℝ × ℝ) :
    Param.travel [s.paths .base] (s.actions.code l r) v ↔
      v = s.actions.code (rho*l) (rho⁻¹*r) := by
  simpa [Actions.run,s.actions.base_code] using s.run [.base] (s.actions.code l r) v

theorem translation (l r : ℝ) (left pos : Bool) (v : ℝ × ℝ) :
    Param.travel ((Actions.unitWord left pos).map s.paths) (s.actions.code l r) v ↔
      v = s.actions.code (l + if left then (if pos then 1 else -1) else 0)
             (r + if left then 0 else (if pos then 1 else -1)) := by
  rw [s.run,s.actions.unit_action]

end System
end Stability.Period.Pull
