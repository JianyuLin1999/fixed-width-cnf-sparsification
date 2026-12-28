import SeventeenSevenFour

/-!
# The seven binary patterns other than 111
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

namespace Seven
variable {A B C : Finset I}

def zeroSide : Fin 3 → Finset (Fin 7) :=
  ![{0,2,4,6},{0,1,4,5},{0,1,2,3}]

def side : Fin 6 → Finset (Fin 7) :=
  ![{0,2,4,6},{0,1,4,5},{0,1,2,3},{1,3,5},{2,3,6},{4,5,6}]

theorem split_pair (he : A.card = 2) (hh : (A ∩ C).card = 1) :
    ∃ i j, A = {i,j} ∧ i ∈ C ∧ j ∉ C := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · have hs : ({i,j} : Finset I) ⊆ C := insert_subset hi (singleton_subset_iff.mpr hj)
      have := card_le_card (subset_inter (Subset.rfl : ({i,j} : Finset I) ⊆ _) hs)
      omega
    exact ⟨i,j,rfl,hi,hj⟩
  by_cases hj : j ∈ C
  · exact ⟨j,i,pair_comm _ _,hj,hi⟩
  have hd : Disjoint ({i,j} : Finset I) C := by simp [hi,hj]
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at hh
  omega

theorem coordinates (hA : A ⊆ Q) (hB : B ⊆ Q) (hC : C ⊆ Q)
    (hq : Q.card = 7) (ha : A.card = 4) (hb : B.card = 4) (hc : C.card = 4)
    (hab : (A ∩ B).card = 2) (hac : (A ∩ C).card = 2) (hbc : (B ∩ C).card = 2)
    (hs : ((A \ B) ∩ C).card = 1) :
    ∃ g : Fin 7 → I, Injective g ∧ univ.image g = Q ∧
      (zeroSide 0).image g = A ∧ (zeroSide 1).image g = B ∧ (zeroSide 2).image g = C := by
  have hpart (F G : Finset I) (E : Finset I) :
      ((F \ G) ∩ E).card + ((F ∩ G) ∩ E).card = (F ∩ E).card := by
    rw [←card_union_of_disjoint (show Disjoint ((F \ G) ∩ E) ((F ∩ G) ∩ E) from
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_inter.mp h).1).2
        (mem_inter.mp (mem_inter.mp h').1).2),←union_inter_distrib_right,sdiff_union_inter]
  have h₁ := hpart A B C
  have h₂ := hpart B A C
  rw [inter_comm B A] at h₂
  have h₃ : (A \ B).card = 2 := by rw [card_sdiff,inter_comm B A,ha,hab]
  have h₄ : (B \ A).card = 2 := by rw [card_sdiff,hb,hab]
  obtain ⟨p₀,p₄,h₀,h₀',h₄'⟩ := split_pair hab (C:=C) (by omega)
  obtain ⟨p₁,p₅,h₅,h₁',h₅'⟩ := split_pair h₄ (C:=C) (by omega)
  obtain ⟨p₂,p₆,h₆,h₂',h₆'⟩ := split_pair h₃ hs
  have h₇ : (A ∪ B).card = 6 := by have := card_union_add_card_inter A B;omega
  have h₈ : (Q \ (A ∪ B)).card = 1 := by rw [card_sdiff_of_subset (union_subset hA hB),hq,h₇]
  obtain ⟨p₃,h₃'⟩ := card_eq_one.mp h₈
  let g : Fin 7 → I := ![p₀,p₁,p₂,p₃,p₄,p₅,p₆]
  have ea : A = {p₀,p₂,p₄,p₆} := by
    rw [←sdiff_union_inter A B,h₀,h₆]
    ext; simp; tauto
  have eb : B = {p₀,p₁,p₄,p₅} := by
    rw [←sdiff_union_inter B A,inter_comm B A,h₀,h₅]
    ext; simp; tauto
  have eq : Q = {p₀,p₁,p₂,p₃,p₄,p₅,p₆} := by
    have h : Q = (Q \ (A ∪ B)) ∪ (A ∪ B) :=
      (sdiff_union_of_subset (union_subset hA hB)).symm
    rw [h,h₃',ea,eb]
    ext; simp; tauto
  have ec : C = {p₀,p₁,p₂,p₃} := by
    have hd : C ⊆ ({p₀,p₁,p₂,p₃} : Finset I) := by
      intro j hj
      have := hC hj
      rw [eq] at this
      simp only [mem_insert,mem_singleton] at this ⊢
      rcases this with h|h|h|h|h|h|h <;> first | tauto | subst j; contradiction
    exact eq_of_subset_of_card_le hd (by
      have h := card_insert_le p₀ ({p₁,p₂,p₃} : Finset I)
      have h' := card_insert_le p₁ ({p₂,p₃} : Finset I)
      have h'' := card_insert_le p₂ ({p₃} : Finset I)
      rw [card_singleton] at h''
      omega)
  have heu : univ.image g = Q := by
    rw [show (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide,eq]
    simp [g]
  have hi : Injective g := by
    have hh : (univ.image g).card = (univ : Finset (Fin 7)).card := by rw [heu,hq];decide
    exact fun i j h => card_image_iff.mp hh (mem_univ i) (mem_univ j) h
  refine ⟨g,hi,heu,?_,?_,?_⟩
  · rw [ea];simp [zeroSide,g]
  · rw [eb];simp [zeroSide,g]
  · rw [ec];simp [zeroSide,g]

end Seven

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
