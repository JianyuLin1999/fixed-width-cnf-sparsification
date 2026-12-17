import CliqueToll

/-!
# Replace a dense link by its center without increasing the bill
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem promote (hq : 0 ≤ q) (hf : Ranked h F) :
    ∃ G, Ranked h G ∧ shields G F ∧ toll q G ≤ toll q F ∧ Capped q G := by
  let P := univ.filter (fun G => Ranked h G ∧ shields G F)
  have he (G : Finset (Point n)) : G ∈ P ↔ Ranked h G ∧ shields G F := by simp [P]
  have hh : F ∈ P := (he F).mpr ⟨hf,fun _ h => h⟩
  obtain ⟨G,hG,hmin⟩ := exists_min_image P (toll q) ⟨F,hh⟩
  obtain ⟨hr,hs⟩ := (he G).mp hG
  refine ⟨G,hr,hs,hmin _ hh,?_⟩
  intro S hn
  let L := G.filter (S ⊆ ·)
  change mass q L ≤ _
  by_cases hl : L.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hl,mass,sum_empty]
    exact pow_nonneg hq _
  obtain ⟨E,hE⟩ := hl
  have hm : S.card ≤ h :=
    (card_le_card (mem_filter.mp hE).2).trans (hr E (mem_filter.mp hE).1).2
  have hL : L ⊆ G := filter_subset _ _
  have hg : G \ L ∪ {S} ∈ P := by
    apply (he _).mpr
    refine ⟨Ranked.union (fun U hu => hr U (mem_sdiff.mp hu).1) ?_,?_⟩
    · intro U hu
      rw [mem_singleton.mp hu]
      exact ⟨card_pos.mpr hn,hm⟩
    intro C hc
    apply hs C
    intro U hu hu'
    by_cases hh' : S ⊆ U
    · exact hc S (mem_union_right _ (mem_singleton_self _)) (hh'.trans hu')
    exact hc U (mem_union_left _ (mem_sdiff.mpr ⟨hu,fun h => hh' (mem_filter.mp h).2⟩)) hu'
  have h₁ := (hmin _ hg).trans (toll_union hq _ _)
  have h₂ : toll q (G \ L) + toll q L = toll q G := sum_sdiff hL
  have h₃ : toll q {S} = factor S.card*q^S.card := by simp [toll]
  have h₄ : factor S.card * mass q L ≤ toll q L := by
    rw [mass,mul_sum]
    exact sum_le_sum fun U hu => mul_le_mul_of_nonneg_right
      (factor_mono (card_le_card (mem_filter.mp hu).2)) (by positivity)
  apply le_of_mul_le_mul_left _ (factor_pos S.card)
  linarith only [h₁,h₂,h₃,h₄]

theorem Capped.pay (hc : Capped q G) (hq : 0 < q) (S : Point n) :
    mass q (G.filter (S ⊆ ·)) / q^S.card ≤ (if S = ∅ then mass q G else 1) := by
  split_ifs with hs
  · subst S; simp
  exact (div_le_one (by positivity)).mpr (hc S (nonempty_iff_ne_empty.mpr hs))

theorem Capped.row (hc : Capped q G) (hq : 0 < q) (X : Point n) :
    (∑ E ∈ G, q^(X ∪ E).card) ≤ q^X.card * (mass q G + 2^X.card) := by
  have h₀ : (∑ S ∈ X.powerset, mass q (G.filter (S ⊆ ·)) / q^S.card)
      ≤ mass q G + 2^X.card := by
    refine (sum_le_sum (g:=fun S => (if S = ∅ then mass q G else 0)+1)
      (fun S _ => (hc.pay hq S).trans (by split_ifs <;> simp))).trans ?_
    rw [sum_add_distrib]
    simp
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (by positivity))
  simp only [mass,sum_filter,sum_div,ite_div,zero_div]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun E _ => ?_
  have hh : q^(X ∪ E).card = q^X.card*(q^E.card/q^(X ∩ E).card) := by
    rw [← mul_div_assoc,eq_div_iff (by positivity),← pow_add,card_union_add_card_inter,pow_add]
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := single_le_sum (f:=fun S : Point n => if S ⊆ E then q^E.card/q^S.card else 0)
    (fun S _ => by split <;> positivity)
    (mem_powerset.mpr (inter_subset_left (s₁:=X) (s₂:=E)))
  simpa only [if_pos inter_subset_right] using h

end
end Typical.Survival
