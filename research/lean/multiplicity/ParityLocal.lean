import ParityBias

/-!
# Conditioning a family without renumbering its variables
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

structure Region (S : Finset (Assignment n)) (G : CNF n) (W : Finset (Fin n)) : Prop where
  legal : ∀ A ∈ S, A ∈ sol G
  closed : ∀ A ∈ S, ∀ B ∈ sol G, (∀ k, k ∉ W → B k = A k) → B ∈ S

theorem Region.pin (h : Region S G W) (ha : (i,a) ∈ c) :
    Region (sectionAt S i a) (G.erase c) (W.erase i) := by
  constructor
  · intro A hA d hd
    exact h.legal A (mem_section.mp hA).1 _ (mem_of_mem_erase hd)
  intro A hA B hB he
  obtain ⟨hs,he'⟩ := mem_section.mp hA
  have hh := (he i (notMem_erase _ _)).trans he'
  refine mem_section.mpr ⟨h.closed _ hs B ?_ (fun j hj =>
    he j (fun hm => hj (mem_of_mem_erase hm))),hh⟩
  intro e hem
  by_cases hr : e = c
  · subst e
    exact ⟨_,ha,hh⟩
  exact hB _ (mem_erase.mpr ⟨hr,hem⟩)

theorem Region.cut (h : Region S G W) (hx : Minimal G X) (hw : width 2 G)
    (hi : i ∈ X) (a : Bool) :
    Region (sectionAt S i a) (G \ incident G X) (W \ X) := by
  constructor
  · intro A hA d hd
    exact h.legal A (mem_section.mp hA).1 d (mem_sdiff.mp hd).1
  intro A hA B hB he
  obtain ⟨hs,he'⟩ := mem_section.mp hA
  have hc : ∀ j ∈ X, B j = A j := by
    intro j hj
    exact he j (fun hm => (mem_sdiff.mp hm).2 hj)
  refine mem_section.mpr ⟨h.closed _ hs B ?_
    (fun j hj => he j (fun hm => hj (mem_sdiff.mp hm).1)),(hc i hi).trans he'⟩
  intro e hem
  by_cases hr : e ∈ incident G X
  · obtain ⟨⟨j,d⟩,hj,ht⟩ := h.legal _ hs e hem
    exact ⟨_,hj,(hc j (hx.inside hw hr hj)).trans ht⟩
  exact hB _ (mem_sdiff.mpr ⟨hem,hr⟩)

theorem preserves (h : A ∈ sol G) (hc : c ∈ G) (hi : ¬uses i c) (a : Bool) :
    ∃ l ∈ c, update A i a l.1 = l.2 := by
  obtain ⟨⟨j,d⟩,hj,he⟩ := h _ hc
  have hn : j ≠ i := fun h => hi ⟨d,h ▸ hj⟩
  exact ⟨_,hj,(update_of_ne hn _ _).trans he⟩

theorem Region.free (h : Region S G W) (hi : i ∈ W) (hf : ∀ c ∈ G, ¬uses i c) :
    subtotal S = 0 := by
  apply balanced (i:=i)
  intro A hA
  exact h.closed _ hA _ (fun c hc => preserves (h.legal _ hA) hc (hf _ hc) _)
    (fun j hj => update_of_ne (ne_of_mem_of_not_mem hi hj).symm _ _)

end
end Flagship.Binary.Parity
