import RemovingZeros

/-!
# Every rejected singleton induces a fixed directed query
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


structure Scene (G : CNF (m*h)) (Y : Alphabet h M) (W : Finset (Fin m → Fin M))
    (I : Finset (Fin m)) (z : Fin m → Fin M) : Prop where
  width : width 2 G
  sound : sol G ⊆ sol (input m Y)
  frozen : Frozen I W
  ref : z ∈ W
  good : ∀ w ∈ W, sample Y w ∈ sol G

def dirty (G : CNF (m*h)) (Y : Alphabet h M) (I : Finset (Fin m)) (z : Fin m → Fin M)
    (i : Fin m) : Finset (Fin h) :=
  univ.filter fun v => test Y I z {(i,v)} ∉ sol G

theorem Scene.base (ha : Scene G Y W I z) (hf : Flat I W q)
    (hy : Regular Y N a ρ) (hs : Slack h M N a T q) : test Y I z ∅ ∈ sol G := by
  by_contra hbad
  obtain ⟨c,hc,hh⟩ := blocked_clause hbad
  have hd : (queries I ∅ c).card ≤ 2 :=
    (query_le _ _ _).trans ((card_filter_le _ _).trans (ha.width c hc))
  obtain ⟨w,hw,hno⟩ := hf.can_avoid ⟨_,ha.ref⟩ hy hs hd
    (fun _ hp => (mem_filter.mp hp).2.1)
  obtain ⟨p,hp,hk⟩ := query_at hh ha.frozen ha.ref hw (ha.good w hw c hc) (by simp)
  exact hno p hp hk

theorem Scene.next (ha : Scene G Y W I z) (hbase : test Y I z ∅ ∈ sol G)
    (hh : 2 ≤ h) (hi : i ∈ I) (hv : v ∈ dirty G Y I z i) :
    ∃ p : Fin m × Fin h, p.1 ∈ I ∧ p ≠ (i,v) ∧
      ∀ w ∈ W, v ∈ Y (w i) → knows Y w p := by
  obtain ⟨c,hc,hbad⟩ := blocked_clause (mem_filter.mp hv).2
  have hp := removed (p₀ := (i,v)) hi (hbase c hc) hbad
  have hneg : (c.filter (fun l => l.2 = false)).card < c.card := by
    apply card_lt_card
    exact ⟨filter_subset _ _,fun hh => by simpa using (mem_filter.mp (hh hp)).2⟩
  let Q := queries I {(i,v)} c
  have hu : Q.card ≤ 1 := by
    have hx : Q.card ≤ _ := query_le I {(i,v)} c
    have hh := ha.width c hc
    omega
  have hget : ∀ w ∈ W, v ∈ Y (w i) → ∃ p ∈ Q, knows Y w p := by
    intro w hw hv
    refine query_at hbad ha.frozen ha.ref hw (ha.good w hw c hc) ?_
    exact fun p hp => (mem_singleton.mp hp).symm ▸ hv
  by_cases hq : Q.Nonempty
  · obtain ⟨p,hp⟩ := hq
    obtain ⟨hpi,hn⟩ := (mem_filter.mp hp).2
    refine ⟨p,hpi,fun h => hn (mem_singleton.mpr h),?_⟩
    intro w hw hv
    obtain ⟨u,hu',hk⟩ := hget w hw hv
    exact (card_le_one.mp hu _ hu' _ hp) ▸ hk
  have hn : 1 < (univ : Finset (Fin h)).card := by simpa using (show 1 < h by omega)
  obtain ⟨u,_,hu⟩ := exists_mem_ne hn v
  exact ⟨(i,u),hi,fun he => hu (Prod.mk.inj he).2,fun w hw hv =>
    False.elim (hq (hget w hw hv |>.imp fun _ h => h.1))⟩

theorem Scene.few (ha : Scene G Y W I z) (hf : Flat I W q)
    (hy : Regular Y N a ρ) (hs : Slack h M N a T q)
    (hh : 2 ≤ h) (hi : i ∈ I) (hp : 0 < ρ*h) :
    ((dirty G Y I z i).card:ℝ) < (2*T+1)*(ρ*h) := by
  have hn := fun v (hv : v ∈ dirty G Y I z i) =>
    ha.next (ha.base hf hy hs) hh hi hv
  have hex : ∀ v : Fin h, ∃ p : Fin m × Fin h, v ∈ dirty G Y I z i →
      p.1 ∈ I ∧ p ≠ (i,v) ∧ ∀ w ∈ W, v ∈ Y (w i) → knows Y w p := by
    intro v
    by_cases hv : v ∈ dirty G Y I z i
    · obtain ⟨p,hp⟩ := hn v hv
      exact ⟨p,fun _ => hp⟩
    · exact ⟨(i,v),fun h => (hv h).elim⟩
  choose f h using hex
  have hq : Queries Y I W i (dirty G Y I z i) f :=
    ⟨fun v hv => (h v hv).1,fun v hv => (h v hv).2.1,fun v hv => (h v hv).2.2⟩
  exact hq.scarce hf ⟨_,ha.ref⟩ hi hy hs hp

end
end Flagship.Binary
