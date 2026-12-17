import PacketCounts

/-!
# Many internal implications force a small list
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

theorem Base.internal (ha : Base Z D e t u a) (hs : h ≤ t*A.card) {g : Fin h → Fin h}
    (hne : ∀ v ∈ A, v ≠ g v)
    (hy : ∀ b ∈ U, ∀ v ∈ A, v ∈ letters D Z e b → g v ∈ letters D Z e b) :
    U.card ≤ p^K + h*(D.card*p)^2 := by
  let T := univ.filter fun z => ∀ v ∈ A, e v ∈ packet D z → e (g v) ∈ packet D z
  have ht : T.card < u^(K+1) := ha.mix.small (g:=e ∘ g) ha.embed hs
    (fun v hv => ha.embed.ne (hne v hv)) (fun _ hz => (mem_filter.mp hz).2)
  let E := univ.filter fun b => Z b ⊆ T
  let P := fun v => crossingList Z (packet D (e v)) (fun _ => packet D (e (g v)))
  have hh : U ⊆ E ∪ A.biUnion P := by
    intro b hb
    by_cases h : Z b ⊆ T
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨z,hz,hn⟩ := not_subset.mp h
    simp only [T,mem_filter,mem_univ,true_and] at hn
    push Not at hn
    obtain ⟨v,hv,h₁,h₂⟩ := hn
    obtain ⟨y,hy',hh'⟩ := letter_mem.mp (hy b hb v hv (letter_mem.mpr ⟨z,hz,h₁⟩))
    have hzy : z ≠ y := fun he => h₂ (he.symm ▸ hh')
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,crossing_mem.mpr
      ⟨z,packet_comm.mp h₁,y,packet_comm.mp hh',hzy,hz,hy'⟩⟩)
  have ha' : A.card ≤ h := (card_le_univ A).trans_eq (Fintype.card_fin _)
  refine (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ha.short T ht) ?_))
  exact (card_biUnion_le_card_mul A P _ (fun _ _ =>
    ha.cross (packet_size ..) (fun _ => packet_size ..))).trans (Nat.mul_le_mul_right _ ha')

/-- A family of points forced by many letters must fit in a single packet. -/
theorem Base.fit (ha : Base Z D e t u a) (hn : (D.card*p)^2 < U.card)
    (hy : ∀ b ∈ U, A ⊆ letters D Z e b) :
    ∃ z, ∀ v ∈ A, e v ∈ packet D z := by
  by_contra! h
  choose f hf hmiss using h
  obtain ⟨v,hv⟩ := show A.Nonempty from ⟨_,hf 0⟩
  let S := packet D (e v)
  let T := fun z => packet D (e (f z))
  have hc : U ⊆ crossingList Z S T := by
    intro b hb
    obtain ⟨z,hz,hz'⟩ := letter_mem.mp (hy b hb hv)
    obtain ⟨y,hy',hh'⟩ := letter_mem.mp (hy b hb (hf z))
    have hzy : z ≠ y := fun he => hmiss z (he.symm ▸ hh')
    exact crossing_mem.mpr ⟨z,packet_comm.mp hz',y,packet_comm.mp hh',hzy,hz,hy'⟩
  exact hn.not_ge ((card_le_card hc).trans (ha.cross (packet_size ..) (fun _ => packet_size ..)))


end
end Flagship.Folded
