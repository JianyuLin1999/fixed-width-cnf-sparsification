import DegreeClass

/-!
# A maximum packing of vertex-disjoint complete graphs
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

def Rows (P : Host n) (k : ℕ) : Prop :=
  (∀ S ∈ P, S.card = k) ∧
    ∀ S ∈ P, ∀ T ∈ P, ∀ v ∈ S, v ∈ T → S = T

def packed (P : Host n) := P.biUnion (powersetCard 2)

theorem many_rows (n : ℕ) (hk : 0 < k) :
    ∃ P : Host n, Rows P k ∧ n < k + P.card * k := by
  let L := ((univ : Finset (Fin n)).powerset.powerset).filter (fun P => Rows P k)
  have mem (P : Host n) : P ∈ L ↔ Rows P k := by simp [L]
  obtain ⟨P,hp,hmax⟩ := exists_max_image L card ⟨∅,(mem _).mpr (by simp [Rows])⟩
  have hr := (mem _).mp hp
  have hu : (vertices P).card ≤ P.card * k := by
    unfold vertices
    refine card_biUnion_le.trans ?_
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => k) hr.1, sum_const,smul_eq_mul]
  have hs : (univ \ vertices P).card < k := by
    by_contra! hh
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr hh
    obtain ⟨hw,he⟩ := mem_powersetCard.mp hS
    have dis : ∀ T ∈ P, ∀ v ∈ S, v ∈ T → False :=
      fun T ht v hv h => (mem_sdiff.mp (hw hv)).2 (supported ht h)
    have hn : S ∉ P := by
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
      exact fun h => dis S h v hv hv
    have h' : Rows (insert S P) k := by
      constructor
      · intro T ht
        rcases mem_insert.mp ht with rfl|h
        · exact he
        exact hr.1 _ h
      intro A ha B hb v hv hv'
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · rfl
      · exact (dis B hb' v hv hv').elim
      · exact (dis A ha' v hv' hv).elim
      · exact hr.2 _ ha' _ hb' v hv hv'
    have hc := hmax _ ((mem _).mpr h')
    rw [card_insert_of_notMem hn] at hc
    omega
  have hw : n ≤ (univ \ vertices P).card + (vertices P).card := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_le_card_sdiff_add_card (s := univ) (t := vertices P))
  exact ⟨P,hr,by omega⟩

theorem packed_edges (P : Host n) : packed P ⊆ pairs n := by
  intro E he
  obtain ⟨S,_,hs⟩ := mem_biUnion.mp he
  exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩

end
end Flagship.Containers.Routing.Universality
