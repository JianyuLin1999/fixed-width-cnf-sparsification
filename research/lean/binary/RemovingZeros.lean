import BlockPairsTwo

/-!
# Negative literals that can rescue tests of one or two zeros
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


variable {c : Clause (m*h)} {p₀ : Fin m × Fin h}

def queries (I : Finset (Fin m)) (D : Finset (Fin m × Fin h)) (c : Clause (m*h)) :=
  ((c.filter fun l => l.2 = false).image fun l => finProdFinEquiv.symm l.1).filter
    fun p => p.1 ∈ I ∧ p ∉ D

theorem query_le (I : Finset (Fin m)) (D : Finset (Fin m × Fin h)) (c : Clause (m*h)) :
    (queries I D c).card ≤ (c.filter (fun l => l.2 = false)).card :=
  (card_filter_le _ _).trans card_image_le

theorem query_at (hc : ∀ l ∈ c, test Y I z D₀ l.1 ≠ l.2)
    (hf : Frozen I W) (hz : z ∈ W) (hw : w ∈ W) (ha : ∃ l ∈ c, sample Y w l.1 = l.2)
    (hd : ∀ p ∈ D₀, knows Y w p) :
    ∃ p ∈ queries I D₀ c, knows Y w p := by
  obtain ⟨⟨x,b⟩,hl,he⟩ := ha
  obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective x
  have hn := hc _ hl
  change test Y I z D₀ (finProdFinEquiv p) ≠ b at hn
  change sample Y w (finProdFinEquiv p) = b at he
  have hi : p.1 ∈ I := by
    by_contra hp
    exact hn ((test_closed hf hw hz p hp).trans he)
  rw [test_open p hi] at hn
  have hu : p ∉ D₀ := by
    intro h
    rw [if_pos h] at hn
    exact hn ((sample_zero.mpr (hd p h)).symm.trans he)
  rw [if_neg hu] at hn
  have hb : b = false := Bool.eq_false_of_not_eq_true (Ne.symm hn)
  rw [hb] at he hl
  exact ⟨p,mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨hl,rfl⟩,
    finProdFinEquiv.symm_apply_apply p⟩,hi,hu⟩,sample_zero.mp he⟩

theorem removed (hp : p₀.1 ∈ I) (ha : ∃ l ∈ c, test Y I z D₀ l.1 = l.2)
    (hc : ∀ l ∈ c, test Y I z (insert p₀ D₀) l.1 ≠ l.2) :
    (finProdFinEquiv p₀,true) ∈ c := by
  obtain ⟨⟨v,b⟩,hl,he⟩ := ha
  obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective v
  have hn := hc _ hl
  change test Y I z (insert p₀ D₀) (finProdFinEquiv p) ≠ b at hn
  change test Y I z D₀ (finProdFinEquiv p) = b at he
  by_cases h : p = p₀
  · subst p
    rw [test_open _ hp] at he hn
    rw [if_pos (mem_insert_self _ _)] at hn
    have hb : b = true := by cases b <;> simp_all only [ne_eq,not_true_eq_false]
    rwa [hb] at hl
  · apply False.elim
    apply hn
    simpa only [test,Equiv.symm_apply_apply,mem_insert,h,false_or] using he

theorem blocked_clause (hh : test Y I z D₀ ∉ sol G) :
    ∃ c ∈ G, ∀ l ∈ c, test Y I z D₀ l.1 ≠ l.2 := by
  change ¬ ∀ c ∈ G, ∃ l ∈ c, test Y I z D₀ l.1 = l.2 at hh
  push Not at hh
  exact hh

end
end Flagship.Binary
