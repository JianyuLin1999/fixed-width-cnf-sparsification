import PacketShared

/-!
# Grouping whole packets at one external block
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary
variable [Fact p.Prime] {γ : ZMod p}
variable {D : Finset (ZMod p)} {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
variable {A S : Finset (Fin h)} {U : Finset (Fin M)} {i j : Fin m}
variable {f : Fin h → Fin m × Fin h}
variable {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)} {Y : Alphabet h M}

/-- Preimages of packets through target points. The ambient direction
count can grow. Only the number of bins enters the list bound. -/
def prepacket (D : Finset (ZMod p)) (e : Fin h → Point p K)
    (f : Fin h → Fin m × Fin h) (S : Finset (Fin h)) (z : Point p K) :=
  S.filter fun v => z ∈ packet D (e (f v).2)

theorem prepacket_total (D : Finset (ZMod p)) (e : Fin h → Point p K)
    (f : Fin h → Fin m × Fin h) (S : Finset (Fin h)) :
    ∑ z, (prepacket D e f S z).card ≤ h*(D.card*p) := by
  let g := fun v => packet D (e (f v).2)
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ)
    (fun v z => z ∈ g v)
  refine he.symm.trans_le ?_
  have he' (v : Fin h) : bipartiteAbove (fun v z => z ∈ g v) univ v = g v := by
    ext z
    simp [bipartiteAbove]
  simp only [he']
  refine (sum_le_card_nsmul _ _ (D.card*p) (fun _ _ => packet_size ..)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem Base.packet_rare (ha : Base Z D e t u a)
    (ht : 0 < t) (hc : 3*h ≤ t*S.card)
    (hs : ∀ z, t*(prepacket D e f S z).card < h) :
    ∃ U : Finset (Fin M), U.card ≤ t*(D.card*p)*p^K ∧
      ∀ b ∉ U, ∀ z, ¬ S ∩ letters D Z e b ⊆ prepacket D e f S z := by
  have hp : 0 < D.card*p := Nat.mul_pos ha.mix.nonempty (Fact.out : p.Prime).pos
  let R := t*(D.card*p)
  have hr : 0 < R := Nat.mul_pos ht hp
  obtain ⟨E,_,he,hfit⟩ := pack_light hr (prepacket_total D e f S) (fun z _ => by
    have hz := Nat.mul_le_mul_right (D.card*p) (hs z).le
    unfold R
    linarith only [hz])
  have hl : ∀ i, h ≤ t*(S \ E i).card := by
    intro i
    have h₁ : t*(E i).card ≤ 2*h := by
      apply Nat.le_of_mul_le_mul_right _ hp
      specialize he i
      unfold R at he
      linarith only [he]
    have h₂ := Nat.mul_le_mul_left t (card_le_card_sdiff_add_card (s:=S) (t:=E i))
    rw [Nat.mul_add] at h₂
    omega
  let U := univ.biUnion fun i => avoids (letters D Z e) (S \ E i)
  refine ⟨U, (card_biUnion_le_card_mul _ _ _ (fun i _ => ha.avoid (hl i))).trans
    (by rw [card_univ,Fintype.card_fin]),?_⟩
  intro b hb z hz
  obtain ⟨i,hi⟩ := hfit z (mem_univ _)
  apply hb
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩⟩
  intro v hv hl
  exact (mem_sdiff.mp hv).2 (hi (hz (mem_inter.mpr ⟨(mem_sdiff.mp hv).1,hl⟩)))

end
end Flagship.Folded
