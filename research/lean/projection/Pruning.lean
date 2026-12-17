import ExactWidth

/-!
# Pruning an arbitrary list of positive supports after sampling
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

variable {S : Finset (Finset V)} {T Q : Finset V}

def area (S : Finset (Finset V)) := S.biUnion id

theorem grow (S : Finset (Finset V)) (T : Finset V) (d : ℕ) (hd : 0 < d) :
    ∃ B ⊆ S, area B ⊆ T ∧ d*B.card ≤ (area B).card ∧
      ∀ U ∈ S, U ⊆ T → (U \ area B).card < d := by
  let options := S.powerset.filter fun B => area B ⊆ T ∧ d*B.card ≤ (area B).card
  have h₀ : options.Nonempty := ⟨∅,by simp [area,options]⟩
  obtain ⟨B,hB,hm⟩ := exists_max_image options card h₀
  obtain ⟨hbs,hq,hc⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hbs,hq,hc,?_⟩
  intro U hu ht
  by_contra! hh
  have hb : U ∉ B := by
    intro he
    have hp : U ⊆ area B := fun _ hi => mem_biUnion.mpr ⟨U,he,hi⟩
    rw [sdiff_eq_empty_iff_subset.mpr hp,card_empty] at hh
    omega
  have he : area (insert U B) = U ∪ area B := by simp [area]
  have hi : insert U B ∈ options := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu (mem_powerset.mp hbs)),?_,?_⟩
    · rw [he]
      exact union_subset ht hq
    rw [card_insert_of_notMem hb,mul_add,mul_one,he,← card_sdiff_add_card]
    omega
  have he' := hm _ hi
  rw [card_insert_of_notMem hb] at he'
  omega

def list (S : Finset (Finset V)) (Q : Finset V) (d : ℕ) :=
  (S.filter fun U => (U \ Q).card < d).biUnion fun U => (U \ Q).powerset

theorem list_size (S : Finset (Finset V)) (Q : Finset V) (d : ℕ) :
    (list S Q d).card ≤ S.card*2^d := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g:=fun _ => 2^d) fun U hu => ?_).trans ?_
  · rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hu).2.le
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

def touch (A : Finset I) (f : I → Finset V) (U : Finset V) :=
  A.filter fun i => ¬Disjoint (f i) U

def outside (A : Finset I) (f : I → Finset V) (L : Finset (Finset V)) :=
  A.filter fun i => f i ∉ L

theorem touch_card (A : Finset I) (f : I → Finset V) (U : Finset V)
    (hp : (↑A : Set I).PairwiseDisjoint f) : (touch A f U).card ≤ U.card := by
  let B := touch A f U
  have he (i : ↥B) : ∃ v ∈ f i.val, v ∈ U := not_disjoint_iff.mp (mem_filter.mp i.property).2
  choose g hg hu using he
  have hi : Function.Injective g := by
    intro i j hh
    apply Subtype.ext
    by_contra h
    exact disjoint_left.mp (hp (mem_filter.mp i.property).1
      (mem_filter.mp j.property).1 h) (hg i) (hh.symm ▸ hg j)
  have h₁ := card_le_card_of_injOn g (fun i _ => hu i) (Set.injOn_of_injective hi)
    (s:=univ)
  simpa [B] using h₁

end
end Robust.Explicit
