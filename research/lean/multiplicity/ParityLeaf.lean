import ParitySparse

/-!
# A free variable or a variable having a unique partner
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

def Leaf (G : CNF n) (i j : Fin n) (a d : Bool) :=
  i ≠ j ∧ {(i,a),(j,d)} ∈ G ∧ ∀ c ∈ G, uses i c → c = {(i,a),(j,d)}

theorem Minimal.inside (h : Minimal G X) (hw : width 2 G) (hc : c ∈ incident G X)
    (hi : (i,a) ∈ c) : i ∈ X := by
  obtain ⟨j,hj,k,hk,_,d,e,rfl⟩ := h.double hc hw
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hi
  rcases hi with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption

theorem Minimal.thin (h : Minimal G X) (hw : width 2 G) :
    ∃ i ∈ X, (bipartiteAbove uses (incident G X) i).card ≤ 1 := by
  by_contra! ho
  have hl : X.card*2 ≤ ∑ i ∈ X, (bipartiteAbove uses (incident G X) i).card := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => ho i hi
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hl
  have hu : ∑ c ∈ incident G X, (bipartiteBelow uses X c).card ≤ (incident G X).card*2 := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun c hc => ?_
    have hs : bipartiteBelow uses X c ⊆ c.image Prod.fst := by
      intro i hi
      obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨_,ha,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (hw _ (incident_mem.mp hc).1))
  have := h.few
  omega

theorem Minimal.either (h : Minimal G X) (hw : width 2 G) :
    ∃ i ∈ X, (∀ c ∈ G, ¬uses i c) ∨ ∃ j ∈ X, ∃ a d, Leaf G i j a d := by
  obtain ⟨i,hi,hl⟩ := h.thin hw
  refine ⟨i,hi,?_⟩
  by_cases ho : ∀ c ∈ G, ¬uses i c
  · exact Or.inl ho
  push Not at ho
  obtain ⟨c,hc,hu⟩ := ho
  have he : ∀ e ∈ G, uses i e → e = c := by
    intro e he hu'
    apply card_le_one.mp hl
    · exact mem_filter.mpr ⟨incident_mem.mpr ⟨he,i,hi,hu'⟩,hu'⟩
    · exact mem_filter.mpr ⟨incident_mem.mpr ⟨hc,i,hi,hu⟩,hu⟩
  obtain ⟨j,hj,k,hk,hn,a,d,rfl⟩ := h.double (incident_mem.mpr ⟨hc,i,hi,hu⟩) hw
  obtain ⟨v,hv⟩ := hu
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  right
  rcases hv with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨k,hk,a,d,hn,hc,he⟩
  exact ⟨j,hj,d,a,Ne.symm hn,by rwa [pair_comm],fun e h₁ h₂ => by
    rw [pair_comm]; exact he e h₁ h₂⟩

end
end Flagship.Binary.Parity
