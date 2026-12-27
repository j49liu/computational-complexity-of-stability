import Stability.Section11.QERemainder
import Stability.Section11.QEPair

/-! The symbolic Cauchy-index loop. Its result counts distinct roots
with signs, including multiple roots and common factors. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial
namespace Line

def edge (u v : Tip) := u.2 * v.2 - bottom u * bottom v

theorem edge_spec (p q : ℝ[X]) : edge (info p) (info q) = boundary p q := by
  rw [edge,bottom_info,bottom_info]
  rfl

theorem bottom_pr : Primrec bottom :=
  int_mul_pr.comp .snd (alt_pr.comp .fst)

theorem edge_pr : Primrec₂ edge :=
  (sub_pr.comp (int_mul_pr.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))
    (int_mul_pr.comp (bottom_pr.comp .fst) (bottom_pr.comp .snd))).to₂

abbrev State := ℤ × ℤ × Line × Line
abbrev Next := Tip × Tip × Line

def update (s : State) (t : Next) : State :=
  (s.1 + s.2.1 * edge t.1 t.2.1,if t.2.1.2 = 0 then 0 else -s.2.1,s.2.2.2,t.2.2)

def move (s : State) : Cases State :=
  post (update s) (both (tip s.2.2.1) (both (tip s.2.2.2) (remainder s.2.2.1 s.2.2.2)))

def value (ρ : Env) (n : ℕ) (s : State) :=
  s.1 + s.2.1 * loop n (poly ρ s.2.2.1) (poly ρ s.2.2.2)

theorem move_spec (ρ : Env) (n : ℕ) (s : State) :
    Gives ρ (move s) (fun r => value ρ n r = value ρ (n+1) s) := by
  rcases s with ⟨a,b,p,q⟩
  apply ((tip_spec ρ p).both ((tip_spec ρ q).both (remainder_spec ρ p q))).post
  rintro ⟨u,v,r⟩ ⟨hu,hv,h⟩
  dsimp only at hu hv h
  subst u v
  simp only [update,value,edge_spec,loop,top_zero,
    (Scale.refl (poly ρ q)).same h n]
  by_cases he : poly ρ q = 0
  · simp [he,boundary,topSign,botSign]
  rw [ite_eq_right he,ite_eq_right he]
  ring

def compute (p q : Line) (n : ℕ) : Cases ℤ :=
  post Prod.fst (run move n (0,1,p,q))

theorem compute_spec (ρ : Env) (p q : Line) (n : ℕ) :
    Gives ρ (compute p q n) (fun z => z = loop n (poly ρ p) (poly ρ q)) := by
  let T := fun i s => value ρ (n-i) s = loop n (poly ρ p) (poly ρ q)
  have h : T 0 (0,1,p,q) := by simp [T,value]
  have hs (i : ℕ) (hi : i < n) (s : State) (he : T i s) : Gives ρ (move s) (T (i+1)) := by
    apply (move_spec ρ (n-(i+1)) s).mono
    intro r hr
    rw [show n-(i+1)+1 = n-i by omega] at hr
    exact hr.trans he
  apply (run_preserves n h hs).post
  intro r hr
  simpa [T,value,loop] using hr

def query (p w : Line) : Cases ℤ :=
  let q := times (diff p) w
  bind (degree q) fun d => compute p q (d+1)

theorem query_spec (ρ : Env) (p w : Line) :
    Gives ρ (query p w)
      (fun z => z = 2 * ∑ x ∈ (poly ρ p).roots.toFinset, sgn ((poly ρ w).eval x)) := by
  unfold query
  apply (degree_spec ρ _).bind
  rintro _ rfl
  apply (compute_spec ρ p _ _).mono
  rintro _ rfl
  rw [poly_times,poly_diff]
  by_cases hp : poly ρ p = 0
  · simp [hp,loop]
  exact tarski hp _

theorem update_pr : Primrec₂ update := by
  have hs := Primrec.fst (α := State) (β := Next)
  have hb := Primrec.fst.comp (Primrec.snd.comp hs)
  have ht := Primrec.snd (α := State) (β := Next)
  have hv := Primrec.fst.comp (Primrec.snd.comp ht)
  have he := edge_pr.comp (Primrec.fst.comp ht) hv
  exact (((plus_pr.comp (Primrec.fst.comp hs) (int_mul_pr.comp hb he)).pair
    ((Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hv) (.const 0)) (.const 0)
      (minus_pr.comp hb)).pair ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))).pair
        (Primrec.snd.comp (Primrec.snd.comp ht)))))).to₂

theorem move_pr : Primrec move := by
  have hu := Primrec.snd.comp (Primrec.snd (α := ℤ) (β := ℤ × Line × Line))
  have hp := Primrec.fst.comp hu
  have hq := Primrec.snd.comp hu
  exact post_pr update_pr
    (both_pr.comp (tip_pr.comp hp) (both_pr.comp (tip_pr.comp hq) (remainder_pr.comp hp hq)))

theorem compute_pr {α : Type} [Primcodable α] {p q : α → Line} {n : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (hn : Primrec n) :
    Primrec (fun z => compute (p z) (q z) (n z)) :=
  post_pr (f := fun _ (s : State) => s.1) (Primrec.fst.comp .snd).to₂
    (run_pr (f := fun _ => move) (move_pr.comp .snd).to₂ hn
      ((Primrec.const 0).pair ((Primrec.const 1).pair (hp.pair hq))))

theorem query_pr : Primrec₂ query := by
  let q := fun z : Line × Line => times (diff z.1) z.2
  have hq : Primrec q := times_pr.comp (diff_pr.comp .fst) .snd
  exact bind_pr (c := fun z => degree (q z)) (f := fun z d => compute z.1 (q z) (d+1))
    (degree_pr.comp hq) (compute_pr (Primrec.fst.comp .fst) (hq.comp .fst)
      (Primrec.succ.comp .snd)).to₂

end Line

end Stability.QE
