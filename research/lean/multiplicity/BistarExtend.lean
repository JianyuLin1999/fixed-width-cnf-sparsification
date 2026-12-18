import BistarShape

/-!
# Adding a fresh one- or two-coordinate factor
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}

theorem Shape.insert_group (h : Shape U s J) (hs : U ⊆ W) (hd : Disjoint D U)
    (hD : D ⊆ W) (ht : Tiny D) : Shape W (s+1) (insert D J) := by
  have ha (E : Finset (Fin n)) (he : E ∈ J) : Disjoint D E :=
    hd.mono_right (h.inside E he)
  have hn : D ∉ J := by
    intro he
    obtain ⟨i,hi⟩ := ht.1
    exact disjoint_left.mp (ha _ he) hi hi
  refine ⟨by rw [card_insert_of_notMem hn,h.count],?_,?_,?_⟩
  · intro E he
    rcases mem_insert.mp he with rfl|h₁
    · exact hD
    exact (h.inside _ h₁).trans hs
  · intro E he
    rcases mem_insert.mp he with rfl|h₁
    · exact ht
    exact h.tiny _ h₁
  intro E he F hf hne
  rcases mem_insert.mp he with heq|he'
  · subst E
    exact ha _ ((mem_insert.mp hf).resolve_left hne.symm)
  rcases mem_insert.mp hf with heq|hf'
  · subst F
    exact (ha _ he').symm
  exact h.apart he' hf' hne

theorem Shape.away (h : Shape U s J) (hd : Disjoint D U) : Disjoint D (support J) :=
  disjoint_left.mpr fun _ hi => h.outside (disjoint_left.mp hd hi)

def liftStar (S : Finset (Assignment n)) (D : Finset (Fin n)) :=
  S.biUnion fun A => star A D

theorem toggle_mem (h : Disjoint D (support J)) (hb : B ∈ box A J) (hi : i ∈ D) :
    toggle B i ∈ box A (insert D J) := by
  obtain ⟨hb,hp⟩ := in_box.mp hb
  apply in_box.mpr
  constructor
  · intro j hj
    rw [support,biUnion_insert, id_eq,mem_union,not_or] at hj
    exact (toggle_else (ne_of_mem_of_not_mem hi hj.1).symm).trans (hb _ hj.2)
  intro E he u hu v hv h₁ h₂
  rcases mem_insert.mp he with rfl|he
  · have ha (k : Fin n) (hk : k ∈ E) (ht : toggle B i k ≠ A k) : k = i := by
      by_contra hn
      exact ht ((toggle_else hn).trans (hb _ (disjoint_left.mp h hk)))
    exact (ha _ hu h₁).trans (ha _ hv h₂).symm
  have hn : i ∉ E := fun he' => disjoint_left.mp h hi (mem_biUnion.mpr ⟨_,he,he'⟩)
  rw [toggle_else (ne_of_mem_of_not_mem hu hn)] at h₁
  rw [toggle_else (ne_of_mem_of_not_mem hv hn)] at h₂
  exact hp _ he _ hu _ hv h₁ h₂

theorem restore (h : Disjoint D (support J)) (hb : B ∈ box A (insert D J))
    (hi : i ∈ D) (hne : B i ≠ A i) : toggle B i ∈ box A J := by
  obtain ⟨hb,hp⟩ := in_box.mp hb
  apply in_box.mpr
  constructor
  · intro j hj
    by_cases he : j = i
    · subst j
      simp only [toggle_here]
      exact (Bool.eq_not_of_ne hne.symm).symm
    rw [toggle_else he]
    by_cases hm : j ∈ D
    · by_contra hn
      exact he (hp _ (mem_insert_self ..) j hm i hi hn hne)
    exact hb _ (by simp [support,hm,show j ∉ J.biUnion id from hj])
  intro E he u hu v hv h₁ h₂
  have hn : i ∉ E := fun he' => disjoint_left.mp h hi (mem_biUnion.mpr ⟨_,he,he'⟩)
  rw [toggle_else (ne_of_mem_of_not_mem hu hn)] at h₁
  rw [toggle_else (ne_of_mem_of_not_mem hv hn)] at h₂
  exact hp _ (mem_insert_of_mem he) _ hu _ hv h₁ h₂

end
end Flagship.Binary.Stars
