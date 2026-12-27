import Stability.AppendixA.TransferInversionPrefix
import Stability.AppendixA.TransferBoundary

/-! # Unique physical inspections on every completed update

No condition on the unused parts of the tape is needed. Only the
projection of its input must match the interpreter's logical input. -/
namespace Stability.Unary
open Transfer Counter.Print

variable {m : ℕ} {A B C H : Type} {K : ℕ} {c : Padding.Cost}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {u v : Medium m H} {x y j T n t : ℕ}

/-- The initialized logical memory is used only to specify the input.
Observations refer to actual tapes at the two physical base states. -/
def Observes (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (x j T n : ℕ) (u v : Medium m H) : Prop :=
  let p := program a b d
  let R := Run (physical a b d)
  ∃ i s l z w, 0 < i ∧ 0 < s ∧ 0 < l ∧ n = l+(s+i) ∧
    memory z = visible m H x j ∧ memory w = visible m H x (j+T) ∧
    R i (.base p.start) u (.base first) z ∧ R s (.base first) z (.base second) w ∧
    R l (.base second) w (.base p.stop) v ∧
    (∀ k h, R k (.base p.start) u (.base first) h ↔ k = i ∧ h = z) ∧
    (∀ k h, R k (.base p.start) u (.base second) h ↔ k = s+i ∧ h = w)

theorem Visits.observe (hv : Visits a b d x y j T t)
    (hu : memory u = start m H x) (hr : Completes a b d n u v) :
    Observes a b d x j T n u v := by
  obtain ⟨i,s,l,_,h₁,h₂,_⟩ := hv
  unfold memory at hu
  unfold Completes physical at hr
  rw [← hu] at h₁
  obtain ⟨i',r,z,_,hr',hz,ha,ha'⟩ := hr.observe (b := program a b d) faithful h₁
  rw [← hz] at h₂
  obtain ⟨s',l',w,_,hl,hw,hb,hc⟩ := ha'.observe (b := program a b d) faithful h₂
  have hi : 0 < i' := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    cases ha
  have hs : 0 < s' := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    cases hb
  have ht : 0 < l' := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    cases hc
  refine ⟨i',s',l',z,w,hi,hs,ht,by omega,hz,hw,ha,hb,hc,?_,?_⟩
  · intro k h
    refine ⟨fun hk => physical_once (.inl rfl) hk ha,?_⟩
    rintro ⟨rfl,rfl⟩
    exact ha
  intro k h
  refine ⟨fun hk => physical_once (.inr rfl) hk (ha.append hb),?_⟩
  rintro ⟨rfl,rfl⟩
  exact ha.append hb

theorem Completes.observes (h : Interpreter a b d K c)
    (hu : memory u = start m H x) (hr : Completes a b d n u v) :
    ∃ j k z z', x = label j k z ∧ memory v = start m H (label j k z') ∧
      Observes a b d x j (Padding.clock c j k) n u v := by
  obtain ⟨j,k,z,z',_,_,hx,hy,hv,_⟩ := hr.sound (Run.splits _) faithful h hu
  exact ⟨j,k,z,z',hx,hy,hv.observe hu hr⟩

theorem Cycle.observes {p q : Boundary} (h : Interpreter a b d K c)
    (hr : Cycle a b d p q n) :
    ∃ u v, Completes a b d n u v ∧ memory u = start m H (enter p) ∧
      Observes a b d (enter p) p.1 (Padding.clock c p.1 p.2.1) n u v := by
  obtain ⟨u,v,o,hu,hv,_⟩ := hr
  obtain ⟨j,k,z,z',hx,_,ho⟩ := hv.observes h hu
  have he : ((p.1,p.2.1,sample p.2.2) : Job) = (j,k,z) := write_inj hx
  obtain ⟨hj,hk,_⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
  subst j k
  exact ⟨u,v,hv,hu,ho⟩

end Stability.Unary
