import SixConvex
import SixOutside
import SixEightTests

/-!
# Replacing a missing neighbor by a word at distance two
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem turn_twice (w : Word) (d : Fin 4) : turn (turn w d) d = w := by
  ext e
  by_cases h : e = d
  · subst e; simp
  rw [turn_there h,turn_there h]

theorem odd_turn (w : Word) (d e f : Fin 4) :
    turn w d ≠ turn (turn w e) f := by
  by_cases h : e = f
  · subst f;rw [turn_twice];exact turn_ne w d
  intro he
  by_cases h' : e = d
  · subst d
    exact turn_ne _ _ he.symm
  have ht := turn_there (w:=w) h'
  rw [he,turn_there h,turn_here] at ht
  tauto

theorem last_two {d e : Fin 4} (hne : d ≠ e) :
    ∃ f g, f ≠ d ∧ f ≠ e ∧ g ≠ d ∧ g ≠ e ∧ f ≠ g ∧
      ∀ l : Fin 4, l = d ∨ l = e ∨ l = f ∨ l = g := by
  obtain ⟨f,g,hfg,h⟩ := card_eq_two.mp
    (show ((univ : Word) \ {d,e}).card = 2 by
      rw [card_sdiff_of_subset (subset_univ _),card_pair hne];decide)
  have hd (l) (hl : l ∈ ({f,g}:Word)) : l ≠ d ∧ l ≠ e := by
    rw [← h] at hl
    simpa using (mem_sdiff.mp hl).2
  obtain ⟨h₁,h₂⟩ := hd f (by simp)
  obtain ⟨h₃,h₄⟩ := hd g (by simp)
  refine ⟨f,g,h₁,h₂,h₃,h₄,hfg,fun l => ?_⟩
  by_cases hm : l ∈ ({d,e}:Word)
  · simp only [mem_insert,mem_singleton] at hm;tauto
  have hn : l ∈ ({f,g}:Word) := h ▸ mem_sdiff.mpr ⟨mem_univ _,hm⟩
  simp only [mem_insert,mem_singleton] at hn;tauto

theorem two_holes {B : Finset Word} {x y z : Word} (hb : B.card ≤ 2) (hx : x ∈ B)
    (hy : y ∈ B) (hz : z ∈ B) (h : y ≠ x) (h' : z ≠ x) : y = z := by
  have hc : (B.erase x).card ≤ 1 := by rw [card_erase_of_mem hx];omega
  exact card_le_one.mp hc y (mem_erase.mpr ⟨h,hy⟩) z (mem_erase.mpr ⟨h',hz⟩)

theorem replace_word {B : Finset Word} {w : Word} {d e : Fin 4} (hb : B.card ≤ 2)
    (hd : turn w d ∈ B) (he : turn w e ∉ B) :
    ∃ f, f ≠ d ∧ f ≠ e ∧ turn w f ∉ B ∧ turn (turn w d) f ∉ B := by
  obtain ⟨f,g,hf,hf',hg,hg',hne,_⟩ := last_two (show d ≠ e from fun h => he (h ▸ hd))
  by_contra! hn
  have h₁ := hn f hf hf'
  have h₂ := hn g hg hg'
  have bad : turn w f ∈ B ∨ turn (turn w d) f ∈ B := or_iff_not_imp_left.mpr h₁
  have bad' : turn w g ∈ B ∨ turn (turn w d) g ∈ B := or_iff_not_imp_left.mpr h₂
  rcases bad with h|h <;> rcases bad' with h'|h'
  · exact turn_inj.ne hne (two_holes hb hd h h' (turn_inj.ne hf) (turn_inj.ne hg))
  · exact odd_turn _ _ _ _ (two_holes hb hd h h' (turn_inj.ne hf) (turn_ne _ _))
  · exact odd_turn _ _ _ _ (two_holes hb hd h' h (turn_inj.ne hg) (turn_ne _ _))
  exact turn_inj.ne hne (two_holes hb hd h h' (turn_ne _ _) (turn_ne _ _))

/-! ## Targets for the replacement tests -/

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem target (_hi : i ∈ P) (he : turn (word M i) e ∉ holes P M) (d : Fin 4) :
    ∃ j ∈ P, j ∉ region P M (word M i) d ∧
      (turn (word M i) d ∉ holes P M → word M j = turn (word M i) d) ∧
      (d ≠ e → j ∈ region P M (word M i) e) ∧
      ∀ f, d ≠ f → turn (word M i) f ∈ holes P M → j ∈ region P M (word M i) f := by
  by_cases hd : turn (word M i) d ∈ holes P M
  · obtain ⟨l,hl,hl',h₁,h₂⟩ := replace_word b.missing hd he
    obtain ⟨j,hj,hj'⟩ := present h₂
    refine ⟨j,hj,?_,fun hn => (hn hd).elim,?_,?_⟩
    · rw [in_region hj,hj',turn_there hl.symm,turn_here];tauto
    · intro hn
      rw [in_region hj,hj',turn_there hl'.symm,turn_there hn.symm]
    intro f hn hf
    have hne : f ≠ l := fun h => h₁ (h ▸ hf)
    rw [in_region hj,hj',turn_there hne,turn_there hn.symm]
  obtain ⟨j,hj,hj'⟩ := present hd
  refine ⟨j,hj,?_,fun _ => hj',?_,?_⟩
  · rw [in_region hj,hj',turn_here];tauto
  · intro hn;rw [in_region hj,hj',turn_there hn.symm]
  intro f hn _
  rw [in_region hj,hj',turn_there hn.symm]

theorem one_test (hi : i ∈ P) (hj : j ∈ P)
    (hx : a.row a.J X) (hi' : i ∈ X) (hk : k ∈ X)
    (he : turn (word M i) e ∉ holes P M)
    (hn : ∀ l ∈ P, word M l = turn (word M i) e → l ∉ X)
    (ht : j ∉ region P M (word M i) d)
    (hd : turn (word M i) d ∉ holes P M → word M j = turn (word M i) d)
    (ho : d ≠ e → j ∈ region P M (word M i) e) :
    ∃ Y, a.row a.J Y ∧ j ∉ Y ∧ i ∈ Y ∧ (k ∈ Y ∨ j ∈ region P M (word M i) e) ∧
      (turn (word M i) d ∈ holes P M → region P M (word M i) d ⊆ Y) := by
  by_cases eq : d = e
  · subst d
    exact ⟨X,hx,hn _ hj (hd he),hi',Or.inl hk,fun h => (he h).elim⟩
  obtain ⟨Y,hy,eY⟩ := a.lift b.wide.ground (b.region_row (word M i) d)
  have hs : region P M (word M i) d ⊆ Y := eY ▸ inter_subset_right
  exact ⟨Y,hy,fun h => ht (eY ▸ mem_inter.mpr ⟨hj,h⟩),
    hs (Axes.locate hi d),Or.inr (ho eq),fun _ => hs⟩

end Outside

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
