import ParityLocal

/-!
# At a leaf, two balanced assignments accompany each remaining assignment
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

def Pure (G : CNF n) (j : Fin n) (d : Bool) := ∀ c ∈ G, (j,!d) ∉ c

theorem Region.raise (h : Region S G W) (hj : j ∈ W) (hp : Pure G j d)
    (ha : A ∈ S) : update A j d ∈ sectionAt S j d := by
  refine mem_section.mpr ⟨h.closed _ ha _ ?_
    (fun k hk => update_of_ne (ne_of_mem_of_not_mem hj hk).symm _ _),update_self ..⟩
  intro c hc
  obtain ⟨⟨i,a⟩,hi,he⟩ := h.legal _ ha _ hc
  by_cases hn : i = j
  · subst i
    have hd : a = d := Bool.not_eq_not.mp fun he' => hp c hc (he' ▸ hi)
    exact ⟨_,hi,(update_self ..).trans hd.symm⟩
  exact ⟨_,hi,(update_of_ne hn _ _).trans he⟩

theorem Leaf.forces (hl : Leaf G i j a d) (ha : A ∈ sol G) (hb : A j = !d) :
    A i = a := by
  obtain ⟨l,hm,he⟩ := ha _ hl.2.1
  rcases mem_insert.mp hm with rfl | hm
  · exact he
  rw [mem_singleton] at hm
  subst l
  change A j = d at he
  simp [he] at hb

theorem Leaf.give (hl : Leaf G i j a d) (h : Region S G W) (hi : i ∈ W)
    (ha : A ∈ sectionAt S j d) (v : Bool) :
    update A i v ∈ sectionAt S j d := by
  obtain ⟨ha,hd⟩ := mem_section.mp ha
  have he : update A i v j = d := (update_of_ne hl.1.symm _ _).trans hd
  refine mem_section.mpr ⟨h.closed _ ha _ ?_
    (fun k hk => update_of_ne (ne_of_mem_of_not_mem hi hk).symm _ _),he⟩
  intro c hc
  by_cases hu : uses i c
  · rw [hl.2.2 c hc hu]
    exact ⟨(j,d),by simp,he⟩
  exact preserves (h.legal _ ha) hc hu v

theorem Leaf.inject (hl : Leaf G i j a d) (h : Region S G W) (hi : i ∈ W)
    (hj : j ∈ W) (hp : Pure G j d) (v : Bool) :
    (sectionAt S j (!d)).card ≤ (sectionAt (sectionAt S j d) i v).card := by
  apply card_le_card_of_injOn (fun A => update (update A j d) i v)
  · intro A hA
    exact mem_section.mpr ⟨hl.give h hi (h.raise hj hp (mem_section.mp hA).1) v,update_self ..⟩
  intro A hA B hB he
  obtain ⟨ha,ha'⟩ := mem_section.mp hA
  obtain ⟨hb,hb'⟩ := mem_section.mp hB
  funext k
  by_cases hk : k = j
  · exact hk.symm ▸ ha'.trans hb'.symm
  by_cases hk' : k = i
  · subst k
    exact (hl.forces (h.legal _ ha) ha').trans (hl.forces (h.legal _ hb) hb').symm
  simpa [update_of_ne hk',update_of_ne hk] using congrFun he k

theorem Leaf.third (hl : Leaf G i j a d) (h : Region S G W) (hi : i ∈ W)
    (hj : j ∈ W) (hp : Pure G j d) :
    subtotal S = subtotal (sectionAt S j (!d)) ∧ 3*(sectionAt S j (!d)).card ≤ S.card := by
  have hh : subtotal (sectionAt S j d) = 0 :=
    balanced (i:=i) fun _ ha => hl.give h hi ha _
  obtain ⟨hu,hv⟩ := split S j d
  rw [hu,hh,zero_add]
  have h₀ := (split (sectionAt S j d) i true).2
  have h₁ := hl.inject h hi hj hp true
  have h₂ := hl.inject h hi hj hp false
  exact ⟨rfl,by simp only [Bool.not_true] at h₀; omega⟩

end
end Flagship.Binary.Parity
