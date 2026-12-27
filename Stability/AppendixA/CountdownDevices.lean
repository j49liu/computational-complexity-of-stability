import Stability.AppendixA.CountdownHeader
import Stability.AppendixA.UnaryPhases

/-! The check, display and decrement share a finite set of work
tracks and one history alphabet. Neither the header nor its length
enters the finite control. -/
namespace Stability.Countdown
open Unary


structure Devices where
  m : ℕ
  H : Type
  A : Type
  B : Type
  finiteH : Fintype H
  finiteA : Fintype A
  finiteB : Fintype B
  a : Device m A H
  d : Device m B H
  valid : ∀ x k z, a.Executes k (start m H x) z → ∃ u, x = writeCode u ∧ Good u
  showIndex : ∀ u, Good u → ∃ i, a.Executes i (start m H (writeCode u))
    (visible m H (writeCode u) u.1)
  decrement : ∀ u, Good u → ∃ i, d.Executes i (start m H (writeCode u))
    (start m H (writeCode (pred u)))

attribute [instance] Devices.finiteH Devices.finiteA Devices.finiteB

theorem devices : Nonempty Devices := by
  obtain ⟨a,_,ha⟩ := partial_algorithm tag_pr
  obtain ⟨b,_,hb⟩ := partial_algorithm dec_pr
  obtain ⟨c,_,hc⟩ := partial_algorithm inc_pr
  let m := max a (max b c)
  obtain ⟨Q,hQ,u,hu⟩ := ha m (by omega)
  obtain ⟨R,hR,v,hv⟩ := hb m (by omega)
  obtain ⟨S,hS,w,hw⟩ := hc m (by omega)
  let H := Tag m Q ⊕ Tag m R ⊕ Tag m S
  let l : Tag m Q ↪ H := ⟨Sum.inl,Sum.inl_injective⟩
  let p : Tag m R ↪ H := ⟨fun x => .inr (.inl x),by intro x y h; cases h; rfl⟩
  let q : Tag m S ↪ H := ⟨fun x => .inr (.inr x),by intro x y h; cases h; rfl⟩
  obtain ⟨A,hA,f,hf,hf'⟩ := clean u l
  obtain ⟨B,hB,g,hg⟩ := Unary.replace v w p q
  refine ⟨⟨m,H,A,B,inferInstance,hA,hB,f,g,?_,?_,?_⟩⟩
  · intro x k z h
    obtain ⟨t,s,hs⟩ := hf' x k z h
    obtain ⟨y,hy⟩ := hu.1 x t s hs
    obtain ⟨r,e,h,_⟩ := test_iff.mp hy
    exact ⟨r,e,h⟩
  · intro r h
    have he : tag (writeCode r) = some r.1 := test_iff.mpr ⟨r,rfl,h,rfl⟩
    obtain ⟨_,_,hr⟩ := hu.2 _ _ he
    exact ⟨_,hf _ _ _ hr⟩
  intro r h
  have he : dec (writeCode r) = some (writeCode (pred r)) := test_iff.mpr ⟨r,rfl,h,rfl⟩
  obtain ⟨_,_,hr⟩ := hv.2 _ _ he
  obtain ⟨_,_,hr'⟩ := hw.2 _ _ (inverse h)
  exact ⟨_,hg _ _ _ _ hr hr'⟩


end Stability.Countdown

