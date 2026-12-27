import Stability.Section02.LocalTaylor

/-! # Indexing local names and restricting entire names

The two c.e. graphs of a local program can be specialized without
deciding any termination question. For an entire name, querying its
cutoff for the unit cube suffices for every smaller rational radius. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Euler Rates.Universal Encodable
variable {n : ℕ}

private theorem specialize {α : Type} [Primcodable α] [Inhabited α] {P : ℕ → α → Prop}
    (hp : REPred (fun t : ℕ × α => P t.1 t.2)) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e a, P e a ↔ U (f e) (encode a) := by
  have h : Scalar.Enumerable (fun e k => P e ((decode (α := α) k).getD default)) := by
    have hq : Primrec (fun z : ℕ × ℕ => (z.1,(decode (α := α) z.2).getD default)) :=
      Primrec.fst.pair (Primrec.option_getD.comp (Primrec.decode.comp .snd) (.const default))
    exact pre hp hq
  obtain ⟨f,hf,he⟩ := universal h
  exact ⟨f,hf,fun e a => by simpa only [encodek,Option.getD_some] using he e (encode a)⟩

private theorem coeff_decode (j : ℕ) (k : Multi n) (v : VectorCode n) :
    (decoder n).coeff j k v ↔ U j.unpair.1
      (@encode (Multi n × VectorCode n) Primcodable.toEncodable (k,v)) := Iff.rfl

private theorem cutoff_decode (j u d N : ℕ) :
    (decoder n).cutoff j u d N ↔ U j.unpair.2
      (@encode (ℕ × ℕ × ℕ) Primcodable.toEncodable (u,d,N)) := Iff.rfl

set_option maxHeartbeats 600000 in
theorem graph_index (p : Program n) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, radius (f e) = radius e ∧
      (∀ k v, (decoder n).coeff (f e).unpair.2 k v ↔ p.coeff e.unpair.2 k v) ∧
      (∀ u d N, (decoder n).cutoff (f e).unpair.2 u d N ↔ p.cutoff e.unpair.2 u d N) := by
  obtain ⟨a,ha,he⟩ := specialize (P := fun e (z : Multi n × VectorCode n) =>
    p.coeff e z.1 z.2) p.coeff_re
  obtain ⟨b,hb,hb'⟩ := specialize (P := fun e (z : ℕ × ℕ × ℕ) =>
    p.cutoff e z.1 z.2.1 z.2.2) p.cutoff_re
  let f (e : ℕ) := Nat.pair e.unpair.1 (Nat.pair (a e.unpair.2) (b e.unpair.2))
  have hf : Primrec f := Primrec₂.natPair.comp (Primrec.fst.comp .unpair)
    ((Primrec₂.natPair.comp ha hb).comp (Primrec.snd.comp .unpair))
  refine ⟨f,hf,fun e => ?_⟩
  have hr : radius (f e) = radius e := by simp only [radius,f,Nat.unpair_pair]
  have hi (k v) : (decoder n).coeff (f e).unpair.2 k v ↔ p.coeff e.unpair.2 k v := by
    rw [coeff_decode]
    simp only [f,Nat.unpair_pair]
    exact (he _ (k,v)).symm
  have hj (u d M) : (decoder n).cutoff (f e).unpair.2 u d M ↔
      p.cutoff e.unpair.2 u d M := by
    rw [cutoff_decode]
    simp only [f,Nat.unpair_pair]
    exact (hb' _ (u,d,M)).symm
  exact ⟨hr,hi,hj⟩

theorem index (p : Program n) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e A F, Name p e A F → Name (decoder n) (f e) A F := by
  obtain ⟨f,hf,ht⟩ := graph_index p
  refine ⟨f,hf,fun e A F h => ?_⟩
  obtain ⟨hr,hi,hj⟩ := ht e
  exact ⟨by simpa only [hr] using h.represents,by simpa only [hi] using h.get,
    by simpa only [hi] using h.exactCoeff,by simpa only [hj,hr] using h.stop,
    by simpa only [hj,hr] using h.tail⟩

def restrict (p : Program n) : Program n where
  coeff := p.coeff
  cutoff e _ d N := p.cutoff e 1 d N
  coeff_re := p.coeff_re
  cutoff_re := by
    have he := Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ)
    have h := pre p.cutoff_re (he.pair ((Primrec.const 1).pair (Primrec.snd.comp .snd)))
    exact h

theorem restrict_name {e : ℕ} {p : Program n} {A : Multi n → Space n}
    {F : Space n → Space n} (h : ExactName p e A F) :
    Name (restrict p) (Nat.pair (Nat.pair 0 0) e) A F := by
  constructor
  · exact fun x _ => h.represents x
  · simpa only [Nat.unpair_pair,restrict] using h.get
  · simpa only [Nat.unpair_pair,restrict] using h.exactCoeff
  · intro u _ d hd
    simpa only [Nat.unpair_pair,restrict] using h.stop 1 d hd
  intro u hu d hd N hN s hs
  simp only [Nat.unpair_pair,restrict] at hN
  simp only [radius,rat,Nat.unpair_pair,Nat.cast_zero,zero_add,div_one] at hu
  refine (Finset.sum_le_sum (s := s) (fun k _ => ?_)).trans (h.tail 1 d hd N hN s hs)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (rat_pos u).le (by rw [Nat.cast_one]; exact hu.le) _

theorem of_entire (n : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e (F : Space n → Space n),
      Power.Accepts e F → Accepts (f e) F := by
  obtain ⟨g,hg,hi⟩ := index (restrict (decoder n))
  refine ⟨_,hg.comp (Primrec₂.natPair.comp (.const (Nat.pair 0 0)) .id),fun e F h => ?_⟩
  obtain ⟨A,hA⟩ := h.2
  exact ⟨h.1,A,hi _ _ _ (restrict_name hA)⟩

end Stability.LocalTaylor
