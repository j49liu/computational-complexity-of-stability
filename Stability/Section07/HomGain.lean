import Stability.Section07.HomMarker
import Stability.Section07.HomTurns
import Stability.Section07.HomUp

/-! On an accepted arc, the number of hits controls both signs of
the phase change. Positive hits give a lower bound between them. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross


variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}

namespace Marker
variable (m : Marker o)

/-- A phase increment on an accepted compact chart trajectory. -/
def Gain (e : ℕ) (u : ℝ) :=
  ∃ (γ : ℝ → U) (a c : ℝ) (θ : ℝ → ℝ), a ≤ c ∧ Arc G N γ a c ∧ o.Accepted e γ a c ∧
    (∀ t ∈ Icc a c, m.Q (γ t) ≠ 0) ∧
    (∀ t ∈ Icc a c, HasDerivAt θ (logarithmic G m.Q (γ t)).im t) ∧ u = θ c - θ a

/-- An increment realized by the lift of a certified run. -/
def Witness (e : ℕ) (u : ℝ) :=
  ∃ (γ : ℝ → U) (c : ℝ) (θ : ℝ → ℝ), 0 ≤ c ∧ Selected o e γ c ∧
    (∀ t ∈ Icc 0 c, HasDerivAt θ (logarithmic G m.Q (γ t)).im t) ∧ u = θ c - θ 0

theorem accepted (hs : Selected o e γ c) : o.Accepted e γ 0 c := by
  obtain ⟨_,_,_,_,_,tr,hc⟩ := hs
  intro t ht x hx h
  have hsig := tr.chain o.site hc o.distinct (o.clear _) ht hx h
  rw [h]
  exact o.passes (o.display x hx _ hsig)

theorem gain {u : ℝ} (hw : m.Witness e u) : m.Gain e u := by
  obtain ⟨γ,c,θ,h,hs,hd,hu⟩ := hw
  exact ⟨γ,0,c,θ,h,hs.1,accepted hs,m.avoids _ _ _ hs,hd,hu⟩

theorem lower (hr : Rates.Universal.U e r) :
    ∃ u, m.Witness e u ∧ (r+1:ℝ)*(2*π) ≤ u := by
  obtain ⟨l,u,v,he,hc,hl⟩ := long_chain d o.numbered hr
  obtain ⟨_,_,_,_,hn,hh⟩ := o.net.lift o.width
  obtain ⟨D,γ,h,_,_,_,hγ,tr⟩ := hh hl
  have hret := tr.returns o.true_hit
  rw [he] at hret
  obtain ⟨time,ht,hm,ha,hd⟩ := hret
  have hs : Selected o e γ D :=
    ⟨fun t ht => ⟨(hγ t ht).1,hn (hγ t ht).2⟩,_,u,l,v,tr,hc⟩
  obtain ⟨θ,hθ,hφ⟩ := m.phase h hs.1 (m.avoids _ _ _ hs)
  refine ⟨_,⟨γ,D,θ,h,hs,hθ,rfl⟩,?_⟩
  simpa using phase_progress hθ (by positivity : 0 < 2*π)
    (fun t h ht => m.positive _ (hs.1 t h).2 ((hφ t h).mpr ht)) time ht
    (fun i => ⟨(hm i).1,(hφ _ (hm i).1).mp (hm i).2⟩) ha hd

theorem upper {u : ℝ} (hu : m.Gain e u) (hr : ¬o.Count e r) :
    |u| ≤ (r+1:ℝ)*(2*π) := by
  obtain ⟨γ,a,c,φ,h,hg,hx,hsafe,hφ,rfl⟩ := hu
  obtain ⟨θ,hd,hθ⟩ := m.phase h hg hsafe
  have heq := Angle.endpoints h (f := fun t => φ t - θ t) (fun t ht => by
    simpa only [sub_self] using (hφ t ht).fun_sub (hd t ht))
  rw [show φ c - φ a = θ c - θ a by linarith]
  apply phase_bound h (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (by positivity)
  intro τ ht hh
  let A := τ 0
  let D := τ (Fin.last r)
  have hs : Icc A D ⊆ Icc a c := Icc_subset_Icc (hh _).1.1 (hh _).1.2
  refine hr ⟨γ,A,D,τ,ht,rfl,rfl,?_,fun t ht => hg t (hs ht),
    fun t ht => hx t (hs ht)⟩
  exact fun i => ⟨⟨ht.monotone (Fin.zero_le _),ht.monotone (Fin.le_last _)⟩,
    (hθ _ (hh i).1).mpr (hh i).2⟩

end Marker


end Stability.Homogeneous
