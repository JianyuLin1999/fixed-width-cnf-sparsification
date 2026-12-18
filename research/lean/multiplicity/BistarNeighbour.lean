import BistarEquivalence

/-!
# The Hall inequality forced by every cover saving one clause
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {F : Fin m → CNF n} {ι : Type}

def neigh (S T : Finset (Assignment n)) := S.filter fun A => ∃ B ∈ T, Near B A

theorem neighbour : A ∈ neigh S T ↔ A ∈ S ∧ ∃ B ∈ T, Near B A := mem_filter

def Expands (S : Finset (Assignment n)) (L : ℕ) :=
  ∀ T ⊆ S, T.card ≤ 2*L*(neigh S T).card

theorem is_star (h : Atomic 1 G) :
    ∃ A D, Tiny D ∧ models G = star A D := by
  obtain ⟨A,J,hj,rfl⟩ := h
  rw [formula_test hj]
  obtain ⟨D,rfl⟩ := card_eq_one.mp hj.count
  exact ⟨_,_,hj.tiny D (mem_singleton_self _),single_star ..⟩

theorem star_local (h : Tiny D) (hs : star A D ⊆ S) (T : Finset (Assignment n)) :
    (T ∩ star A D).card ≤ 2*(neigh S T ∩ star A D).card := by
  have ha : A ∈ star A D := in_star.mpr (Or.inl rfl)
  have hb (i : Fin n) (hi : i ∈ D) : toggle A i ∈ star A D :=
    in_star.mpr (Or.inr ⟨i,hi,rfl⟩)
  have he := card_image_of_injective D (toggle_inj A)
  by_cases hm : A ∈ T
  · have hx : D.image (toggle A) ⊆ neigh S T ∩ star A D := by
      intro B hB
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
      exact mem_inter.mpr ⟨neighbour.mpr ⟨hs (hb i hi),_,hm,i,rfl⟩,hb i hi⟩
    have hh := card_le_card hx
    have h₁ := card_le_card (inter_subset_right (s₁:=T) (s₂:=star A D))
    rw [star_size] at h₁
    have := card_pos.mpr h.1
    omega
  by_cases hn : (T ∩ star A D).Nonempty
  · have hx : T ∩ star A D ⊆ D.image (toggle A) := by
      intro B hB
      obtain ⟨hB,hb⟩ := mem_inter.mp hB
      exact (mem_insert.mp hb).resolve_left (fun he => hm (he ▸ hB))
    have h₁ := card_le_card hx
    obtain ⟨B,hB⟩ := hn
    obtain ⟨hB,hb⟩ := mem_inter.mp hB
    obtain ⟨i,_,heq⟩ := (in_star.mp hb).resolve_left (fun he => hm (he ▸ hB))
    have hh : A ∈ neigh S T ∩ star A D :=
      mem_inter.mpr ⟨neighbour.mpr ⟨hs ha,_,hB,Near.symm ⟨i,heq⟩⟩,ha⟩
    have := card_pos.mpr ⟨_,hh⟩
    have := h.2
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

theorem swap (F : Fin m → CNF n) (T : Finset (Assignment n)) :
    ∑ A ∈ T, Multiplicity.load F A = ∑ i, (T ∩ models (F i)).card := by
  simp_rw [load_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he : T ∩ models (F i) = T.filter (fun A => A ∈ sol (F i)) := by ext; simp
  simp [he,Hit]

theorem expands_of_feasible (h : Feasible 1 L S) : Expands S L := by
  obtain ⟨m,F,⟨hc,hl⟩,hf⟩ := exact_iff.mp h
  intro T ht
  have hh : T.card ≤ ∑ A ∈ T, Multiplicity.load F A := by
    have h₁ : ∀ A ∈ T, 1 ≤ Multiplicity.load F A := fun A ha =>
      positive_load.mpr (by rw [hc]; exact ht ha)
    simpa using sum_le_sum h₁
  have hu : ∑ A ∈ neigh S T, Multiplicity.load F A ≤ (neigh S T).card * L :=
    (sum_le_card_nsmul _ _ L fun A _ => hl A).trans_eq (by simp)
  have he : ∑ i, (T ∩ models (F i)).card ≤ 2*∑ i, (neigh S T ∩ models (F i)).card := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨A,D,hD,hE⟩ := is_star (hf i)
    rw [hE]
    apply star_local hD
    rw [←hE]
    intro B hb
    change B ∈ (↑S : Set _)
    rw [←hc]
    exact ⟨i,model.mp hb⟩
  rw [swap] at hh hu
  exact (hh.trans he).trans ((Nat.mul_le_mul_left 2 hu).trans_eq (by ring))

end
end Flagship.Binary.Stars
