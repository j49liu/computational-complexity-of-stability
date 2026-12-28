import Stability.AppendixD.Offsets.Blocks

/-! Build the positive offsets by concatenation. Canceling quarters
ensure that the list is nonempty even for a zero signal. -/
noncomputable section
namespace Stability.Isolation.Offsets
open Real Clock Entry Filter Arithmetic

theorem empty_blocks (L : ℕ) : Blocks L (fun _ => 0) 0 0 [] :=
  ⟨.const _,by simp,.cancel _ _ _ _ (by simp [read,harmonics]),
    .cancel _ _ _ _ (by simp [read,harmonics])⟩

def padding := [constant 0,constant (1/4),constant (1/2),constant (1/2)+constant (1/4)]

theorem padding_read (e : ℕ) (s : ℝ) : read padding e s = quarters 0 := by
  simp [read,padding,quarters]

theorem pad_blocks (L : ℕ) : Blocks L (fun _ => 0) 0 0 padding := by
  refine ⟨.const _,by simp [padding],.cancel _ _ _ _ ?_,.cancel _ _ _ _ ?_⟩
  · intro e s; rw [padding_read]; exact quarters_cancel (.inl rfl) _
  · intro e s; rw [padding_read]; exact quarters_cancel (.inr rfl) _

theorem realize {F : Signal} (h : Expands F) :
    ∀ᶠ L in atTop, ∃ c l r, Blocks L c F 0 l ∧ Blocks L c 0 F r := by
  induction h with
  | zero => exact Eventually.of_forall fun L =>
      ⟨_,_,_,empty_blocks L,empty_blocks L⟩
  | wave a p =>
    filter_upwards [eventually_ge_atTop a.d] with L hL
    let t := param^M L * a
    refine ⟨budget a,first p t,second p t,
      ⟨budget_pr a,?_,active a p hL ?_,.cancel _ _ _ _ ?_⟩,
      ⟨budget_pr a,?_,.cancel _ _ _ _ ?_,active a p hL ?_⟩⟩
    · simp [first,half]
    · simp [first_active,t]
    · simp [first_inactive]
    · simp [second]
    · simp [second_inactive]
    · simp [second_active,t]
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with L hi hj
    obtain ⟨c,l,r,hl,hr⟩ := hi
    obtain ⟨d,u,v,hu,hv⟩ := hj
    refine ⟨fun e => c e+d e,l++u,r++v,?_,?_⟩
    · have h := hl.append hu
      simp only [Pi.zero_apply,add_zero] at h
      exact h
    · have h := hr.append hv
      simp only [Pi.zero_apply,add_zero] at h
      exact h

variable {F G H J : Signal} {L : ℕ} {c : ℕ → ℕ} {l : List Entry}

theorem Blocks.congr (h : Blocks L c F G l)
    (hf : ∀ e s, 0 < s → F e s = H e s)
    (hg : ∀ e s, 0 < s → G e s = J e s) : Blocks L c H J l := by
  refine ⟨h.prim,h.length,fun e s hs hu => ?_,fun e s hs hu => ?_⟩
  · rw [← hf e s hs]
    exact h.h₁ e s hs hu
  · rw [← hg e s hs]
    exact h.h₂ e s hs hu

theorem positive (hf : Expands F) (hg : Expands G) :
    ∃ L c l, 1 ≤ L ∧ 0 < List.length l ∧ Blocks L c F G l := by
  obtain ⟨L,hL,hf',hg'⟩ := ((eventually_ge_atTop 1).and ((realize hf).and (realize hg))).exists
  obtain ⟨c,l,_,hl,_⟩ := hf'
  obtain ⟨d,_,r,_,hr⟩ := hg'
  have h : Blocks L (fun e => c e+d e+0) F G ((l++r)++padding) := by
    simpa only [Pi.zero_apply,add_zero,zero_add] using (hl.append hr).append (pad_blocks L)
  exact ⟨L,_,_,hL,by simp [padding],h⟩

abbrev Test := ℕ → ℝ → ℝ
def signal (f : Test) : Signal := fun e s => f e s
def pull (f : Test) : Test := fun e s => f e s⁻¹

theorem positive_spectral {f g : Test} (hf : Spectral f) (hg : Spectral g) :
    ∃ L c l, 1 ≤ L ∧ 0 < List.length l ∧ Blocks L c (signal (pull f)) (signal (pull g)) l := by
  obtain ⟨F,hf',he⟩ := spectral_expands hf
  obtain ⟨G,hg',he'⟩ := spectral_expands hg
  obtain ⟨L,c,l,hL,hl,h⟩ := positive hf' hg'
  exact ⟨L,c,l,hL,hl,h.congr he he'⟩

end Stability.Isolation.Offsets
