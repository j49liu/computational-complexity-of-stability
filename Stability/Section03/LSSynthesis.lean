import Stability.Section03.LSCompile

/-! A single fixed list of actual flows with a smooth remainder
realizes the test in Lemma 3.3. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology ContDiff Set Stability.Pulses.Lie Real Rows

def Letter.speed (l : Letter) (e : ℕ) (t : Time) (ε : ℝ) := l.α e t * ε^l.n

def Letter.path (l : Letter) (e : ℕ) (t : Time) (ε : ℝ) (x : State) (s : ℝ) :=
  l.k.atTime (s*l.speed e t ε) x

def Letter.field (l : Letter) (e : ℕ) (t : Time) (ε : ℝ) (x : State) :=
  l.speed e t ε • l.k.field x

def Runs : List Letter → ℕ → Time → ℝ → State → State → Prop
  | [],_,_,_,x,y => y = x
  | l::w,e,t,ε,x,y =>
    let u := l.path e t ε x
    u 0 = x ∧ (∀ s ∈ Icc (0:ℝ) c, HasDerivAt u (l.field e t ε (u s)) s) ∧
      Runs w e t ε (u c) y

theorem c_pos : 0 < c := by unfold c; positivity

theorem no_pole {x b : ℝ} (h : c * |b| * |x| < 1) (s : ℝ) (hs : s ∈ Icc (0:ℝ) c) :
    1-s*b*x ≠ 0 := by
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg b)) (abs_nonneg x)
  have h' : |s*b*x| < 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1]
    exact hle.trans_lt h
  exact (sub_pos.mpr ((le_abs_self _).trans_lt h')).ne'

theorem run_cons (l : Letter) (w : List Letter) (e : ℕ) (t : Time) (ε : ℝ) (x y : State)
    (hp : l.k = .quad → c * |l.speed e t ε| * |x.1| < 1)
    (h : Runs w e t ε ((l.op e t).run (ε,x)) y) : Runs (l::w) e t ε x y :=
  ⟨by simp [Letter.path],fun s hs => l.k.scaled (fun h => no_pole (hp h) s hs),h⟩

theorem run_near (w : List Letter) (e : ℕ) (t : Time) (x : State) :
    ∀ᶠ z : Arg in 𝓝 (0,x), Runs w e t z.1 z.2 ((eval w e t).run z) := by
  induction w generalizing x with
  | nil => exact Eventually.of_forall (fun _ => rfl)
  | cons l w ih =>
    have ht : Tendsto (fun z : Arg => (z.1,(l.op e t).run z)) (𝓝 (0,x))
        (𝓝 (0,(l.op e t).run (0,x))) :=
      continuousAt_fst.tendsto.prodMk_nhds ((l.op e t).smooth x).continuousAt.tendsto
    have hsmall : ∀ᶠ z : Arg in 𝓝 (0,x), l.k = .quad →
        c * |l.speed e t z.1| * |z.2.1| < 1 := by
      by_cases hk : l.k = .quad
      · have hc : Continuous (fun z : Arg => c * |l.speed e t z.1| * |z.2.1|) := by
          unfold Letter.speed; fun_prop
        have h₀ : c * |l.speed e t 0| * |x.1| < 1 := by
          simp [Letter.speed,zero_pow (l.ok hk).ne']
        exact ((hc.continuousAt (x := (0,x))).eventually (gt_mem_nhds h₀)).mono
          (fun _ hz _ => hz)
      exact Eventually.of_forall (fun _ h => (hk h).elim)
    filter_upwards [hsmall,ht.eventually (ih _)] with z hz h
    exact run_cons l w e t z.1 z.2 _ hz h

theorem synthesis {m : ℕ} (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D : ℕ) :
    ∃ (w : List Letter) (b M : ℕ), 0 < b ∧ 0 < M ∧ ∀ (e : ℕ) (t : Time),
      Lead (eval w e t) b (fun x => (c^M * test P a D e t x.1 x.2,0)) := by
  obtain ⟨m,hm,hgen⟩ := Lie.synthesis P a D
  obtain ⟨K,hK⟩ := compile hgen
  obtain ⟨w,b,h⟩ := hK K le_rfl _ legal_one
  refine ⟨w,b,K+m,(h 0 ⟨1,one_pos⟩).pos,by omega,fun e t => ?_⟩
  convert h e t using 1
  funext z
  ext <;> simp [pair,scale,pow_add,mul_assoc]

theorem flow_word {m : ℕ} (P : MvPolynomial (Vars m) ℤ) (a : Axis m → ℕ) (D : ℕ) :
    ∃ (w : List Letter) (b M : ℕ), 0 < b ∧ 0 < M ∧ ∀ (e : ℕ) (t : Time),
      ∃ R : Map, Smooth R ∧ ∀ x, ∀ᶠ z : Arg in 𝓝 (0,x),
        Runs w e t z.1 z.2
          (z.2 + z.1^b • ((c^M * test P a D e t z.2.1 z.2.2,0):State) +
            z.1^(b+1) • R z) := by
  obtain ⟨w,b,M,hb,hM,h⟩ := synthesis P a D
  refine ⟨w,b,M,hb,hM,fun e t => ?_⟩
  obtain ⟨R,hR,he⟩ := (h e t).expansion
  refine ⟨R,hR,fun x => ?_⟩
  filter_upwards [run_near w e t x] with z hz
  rcases z with ⟨ε,y⟩
  rwa [he] at hz

end Stability.Pulses.Word
