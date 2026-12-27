import Stability.AppendixA.PanelReport

/-! A completed display exposes the value produced by its logical
device. No upper bound on the block width is needed in this direction. -/
namespace Stability.Panel
open Transfer Wire Unary


variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

variable {Q : Type} [Fintype Q] {d : Device m Q H} {i : Bool}

theorem projects (h : (display d i).Exec (sheet x n l r) w v) (hx : x+1 < n) :
    v = sheet x n l r ∧ ∃ t z, d.Executes t (start m H x) z ∧
      ∀ j, z = visible m H x j → Shown i j w := by
  obtain ⟨rfl,a,y,ha,rfl⟩ := visit_iff.mp h
  refine ⟨rfl,?_⟩
  have hs := (silent_work d).quiet ha
  unfold work at ha
  obtain ⟨p,q,u,rfl,hp,hq⟩ := ha.cut
  obtain ⟨p₁,p₂,t,rfl,h₁,h₂⟩ := hp.cut
  obtain ⟨z,rfl,hz,k,_,_,hk⟩ := Wire.project h₁ ((start_fits _ _ _ _).mpr hx)
  refine ⟨k,z,hk,fun j he => ?_⟩
  subst z
  obtain ⟨v,rfl,hv,_,_,_,he⟩ := Wire.project h₂ hz
  obtain ⟨_,rfl⟩ := Logical.Run.unique_end (prepare m H).branch (prepare m H).last he
    (prepared x j)
  obtain ⟨b,_,hr⟩ := Sweep.replay hv l r
  obtain ⟨rfl,_⟩ := hq.unique hr
  let L := (p₁ ++ pause none :: p₂) ++ [pause none]
  have hh : (p₁ ++ pause none :: p₂) ++ pause none :: Sweep.log x j b = L ++ Sweep.log x j b :=
    by simp [L]
  rw [hh] at hs ⊢
  exact shown_report L _ _ _ i hs

theorem computed (h : (display d i).Exec (sheet x n l r) w v) (hx : x+1 < n)
    {t : ℕ} (hr : d.Executes t (start m H x) (visible m H x j)) :
    v = sheet x n l r ∧ Shown i j w := by
  obtain ⟨hv,_,_,h',ha⟩ := projects h hx
  exact ⟨hv,ha j (Logical.Run.unique_end d.branch d.last h' hr).2⟩

theorem update {t : ℕ} (h : (machine d).Exec (sheet x n l r) w v) (hx : x+1 < n)
    (hr : d.Executes t (start m H x) (start m H y)) :
    v = sheet y n l r ∧ y+1 < n ∧ Quiet w := by
  have hs := (silent_machine d).quiet h
  obtain ⟨_,rfl,hf,_,_,_,he⟩ := Wire.project h ((start_fits _ _ _ _).mpr hx)
  obtain ⟨_,rfl⟩ := Logical.Run.unique_end d.branch d.last he hr
  exact ⟨rfl,(start_fits ..).mp hf,hs⟩


end Stability.Panel
