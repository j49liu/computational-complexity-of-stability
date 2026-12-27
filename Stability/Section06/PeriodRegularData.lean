import Stability.Section06.PeriodRegular
import Stability.Section06.PeriodRecover

/-! # Rational reconstruction for arbitrary polynomial free data -/
noncomputable section
namespace Stability.Period.Routing
open Set

variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

namespace Regular
variable {a b c x y t : Point ι → ℝ}

theorem fitData (ha : Regular K a) (hb : Regular K b) (hc : Regular K c)
    (hx : Regular K x) (hy : Regular K y) (ht : Regular K t)
    (hn : ∀ z ∈ K, Sep (a z) (b z)) (hm : ∀ z ∈ K, Sep (a z*b z) (c z)) :
    Regular K (fun z => fit (a z) (b z) (c z) (x z) (y z) (t z)) ∧
    Regular K (fun z => fitD (a z) (b z) (c z) (x z) (y z) (t z)) ∧
    Regular K (fun z => fitL (a z) (b z) (c z) (x z) (y z) (t z)) ∧
    Regular K (fun z => fitR (a z) (b z) (c z) (x z) (y z) (t z)) := by
  have hi := ha.interp hb hx hy zero hn
  have hj := (ha.mul hb).left' hc hi zero ht hm
  exact ⟨(ha.mul hb).interp hc hi zero ht hm,(ha.mul hb).right' hc hi zero ht hm,
    (ha.left' hb hx hy zero hn).add (hb.mul hj),(ha.right' hb hx hy zero hn).add (ha.mul hj)⟩

theorem sqQ (ha : Regular K a) (hb : Regular K b) (hx : Regular K x) (ht : Regular K t)
    (hn : ∀ z ∈ K, Sep ((a z)^2) ((b z)^2)) :
    Regular K (fun z => sqQuot (a z) (b z) (x z) (t z)) :=
  (((ha.pow 2).left' (hb.pow 2) hx hx.neg zero hn).add ((hb.pow 2).mul ht)).mul
    (((ha.pow 2).right' (hb.pow 2) hx hx.neg zero hn).add ((ha.pow 2).mul ht))

theorem cancel' (ha : Regular K a) (hb : Regular K b) (hx : Regular K x) (hy : Regular K y)
    (hn : ∀ z ∈ K, Sep (a z) (b z)) :
    Regular K (fun z => cancel (a z) (b z) (x z) (y z)) :=
  ((ha.mul hy).add (hb.mul hx)).div ((ha.pow 2).add (hb.pow 2))
    (fun z hz => (hn z hz).ne')

end Regular

inductive Output | angle | radius₁ | radius₂ | ordinate₁ | ordinate₂ | base
  deriving DecidableEq

instance : Fintype Output :=
  ⟨{.angle,.radius₁,.radius₂,.ordinate₁,.ordinate₂,.base}, by intro i; cases i <;> simp⟩

def reconstruct (d : Data) : Point Output
  | .angle => d .u
  | .radius₁ => r d
  | .radius₂ => q d
  | .ordinate₁ => y d
  | .ordinate₂ => z d
  | .base => v d

def OnCurves (p : Point Output) : Prop :=
  curve (p .angle) (p .base) (p .ordinate₁) ((p .radius₁)^4) ∧
  curve (p .angle) (p .base) (p .ordinate₂) ((p .radius₂)^4/4)

variable {d : Point ι → Data}

open Regular

theorem regular_factors (hd : ∀ i, Regular K (fun w => d w i))
    (h : ∀ w ∈ K, Admissible (d w)) :
    Regular K (Q ∘ d) ∧ Regular K (J ∘ d) ∧ Regular K (ratioQuot ∘ d) ∧
    Regular K (firstQuot ∘ d) ∧ Regular K (secondQuot ∘ d) ∧
    Regular K (q ∘ d) ∧ Regular K (L ∘ d) := by
  have hf : Regular K (F ∘ d) := (hd .rp).mul (hd .rm)
  have hg : Regular K (G ∘ d) := (hd .qp).mul (hd .qm)
  have hr : Regular K (r ∘ d) := hf.mul (hd .H)
  have hp : Regular K (plus ∘ d) := ((hd .hp).pow 2).sub two
  have hm : Regular K (minus ∘ d) := ((hd .hm).pow 2).sub two
  have hs := (hd .hp).mul hr
  have ht := (hd .hm).neg.mul hr
  obtain ⟨hq,hQ,hu,hv⟩ := hp.fitData hm hg hs ht (hd .B)
    (fun w hw => (h w hw).ratio) (fun w hw => (h w hw).ratiosG)
  have hq' : Regular K (q ∘ d) := hq
  have hb := (hu.mul (hq'.add hs)).add (hr.pow 2)
  have hc := (hv.mul (hq'.add ht)).add (hr.pow 2)
  have hratio : Regular K (ratioQuot ∘ d) :=
    ((hp.mul hc).add (hm.mul hb)).div ((hp.pow 2).add (hm.pow 2))
      (fun w hw => (h w hw).ratio.ne')
  have h₂ := two.mul (hr.pow 2)
  have hxf (w) (hw : w ∈ K) := (h w hw).hF
  have hxg (w) (hw : w ∈ K) := (h w hw).hG
  have hf' : Regular K (targetF ∘ d) := ((hd .rp).pow 2).interp ((hd .rm).pow 2)
    (hq'.pow 2) (hq'.pow 2).neg zero hxf
  have hg' : Regular K (targetG ∘ d) := ((hd .qp).pow 2).interp ((hd .qm).pow 2)
    h₂ h₂.neg zero hxg
  obtain ⟨hl,hj,ha,hb'⟩ := (hf.pow 2).fitData (hg.pow 2) (hp.mul hm) hf' hg' (hd .J)
    (fun w hw => (h w hw).coords) (fun w hw => (h w hw).split)
  exact ⟨hQ,hj,hratio,(hd .rp).sqQ (hd .rm) (hq'.pow 2) ha hxf,
    (hd .qp).sqQ (hd .qm) h₂ hb' hxg,hq',hl⟩

set_option maxHeartbeats 600000 in
theorem regular_reconstruction (hd : ∀ i, Regular K (fun w => d w i))
    (h : ∀ w ∈ K, Admissible (d w)) :
    ∀ i, Regular K (fun w => reconstruct (d w) i) := by
  obtain ⟨hQ,hJ,ht,hf',hg',hq,hl⟩ := regular_factors hd h
  have hf : Regular K (F ∘ d) := (hd .rp).mul (hd .rm)
  have hg : Regular K (G ∘ d) := (hd .qp).mul (hd .qm)
  have hr : Regular K (r ∘ d) := hf.mul (hd .H)
  have hu := (hd .u).pow 4
  have hD : Regular K (D ∘ d) :=
    ((ht.neg.mul ((hq.pow 2).add (two.mul (hr.pow 2)))).mul
      (one.add (((hr.pow 4).mul (hq.pow 4)).mul hu))).div hJ (fun w hw => (h w hw).hJ)
  have ha := (four.mul (hr.pow 4)).sub (hq.pow 4)
  have hp : Regular K (plusQuot ∘ d) := hf'.add
    (((hf.pow 2).mul ((hd .H).pow 4)).mul (four.add ((ha.mul (hq.pow 4)).mul hu)))
  have hm : Regular K (minusQuot ∘ d) := hg'.add
    (((hg.pow 2).mul (hQ.pow 4)).mul (one.sub ((ha.mul (hr.pow 4)).mul hu)))
  have hy : Regular K (y ∘ d) := (hl.cancel' (hg.pow 2) (hl.sub hD) hm
    (fun w hw => (h w hw).separated.2)).div (two.mul (hQ.pow 2))
    (fun w hw => mul_ne_zero (by norm_num) (pow_ne_zero _ (h w hw).hQ))
  have hz : Regular K (z ∘ d) := (hl.cancel' (hf.pow 2) (hl.add hD) hp
    (fun w hw => (h w hw).separated.1)).div (four.mul ((hd .H).pow 2))
    (fun w hw => mul_ne_zero (by norm_num) (pow_ne_zero _ (h w hw).hH))
  have hv : Regular K (v ∘ d) :=
    (((two.sub (hy.pow 2)).sub (hz.pow 2)).sub
      (((four.mul (hr.pow 8)).add ((hq.pow 8).div four (by intros; norm_num))).mul hu)).div
        ((four.mul (hr.pow 4)).add (hq.pow 4)) (fun w hw => (h w hw).pos.ne')
  intro i
  cases i
  · exact hd .u
  · exact hr
  · exact hq
  · exact hy
  · exact hz
  · exact hv

end Stability.Period.Routing
