import CrossChance

/-!
# Preserving every legal insertion at the balance point
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable {I J : Type*} [DecidableEq V] {s : Finset I} {t : Finset J} {f : I → Finset V} {g : J → Finset V} {A X Y E : Finset V}


theorem join_mono {x y v w : ℝ} (hx : x ≤ v) (hy : y ≤ w) (hv : v ≤ 1) (hw : w ≤ 1) :
    join x y ≤ join v w :=
  sub_le_sub_left (mul_le_mul (sub_le_sub_left hx _) (sub_le_sub_left hy _)
    (sub_nonneg.mpr hw) (sub_nonneg.mpr (hx.trans hv))) _

theorem join_scale {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c * join x y ≤ join (c*x) (c*y) := by
  unfold join
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hx hy) hc) (sub_nonneg.mpr hc')]

theorem half (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (hf : (↑s : Set I).PairwiseDisjoint f) (h : avoids s f A) :
    a^A.card * side p s f ∅ ≤ side p s f A :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha (by linarith)
    (card_le_card (show s.biUnion f ∩ A ⊆ A from inter_subset_right))) (side_nn hp hp' _ _ _)).trans
      (side_lower hp hp' ha ha' hf h)

theorem survives (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (hg : (↑t : Set J).PairwiseDisjoint g)
    (hd : Disjoint (s.biUnion f) (t.biUnion g)) (hi : ∀ u ∈ s, (f u).card = i)
    (hn : ¬ avoids s f A) (ht : avoids t g A)
    (hb : a^i * (side p s f ∅ + side p t g ∅) ≤ side p t g ∅) :
    a^A.card * join (side p s f ∅) (side p t g ∅) ≤ join (side p s f A) (side p t g A) := by
  have h₁ := side_nn hp hp' s f ∅
  have h₂ := side_nn hp hp' t g ∅
  have h₄ := side_le hp hp' t g A
  have hx : join (side p s f ∅) (side p t g ∅) ≤ side p s f ∅ + side p t g ∅ := by
    unfold join
    linarith only [mul_nonneg h₁ h₂]
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg ha _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha (by linarith)
    (complete hn hi hd)) (add_nonneg h₁ h₂)).trans ?_
  rw [pow_add,mul_comm (a^i),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg ha _)).trans
    ((side_lower hp hp' ha ha' hg ht).trans ?_)
  unfold join
  linarith only [mul_nonneg (side_nn hp hp' s f A) (sub_nonneg.mpr h₄)]

theorem cross_test [Fintype V] (hp : 0 < p) (hp' : p < 1/2) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (hf : (↑s : Set I).PairwiseDisjoint f) (hg : (↑t : Set J).PairwiseDisjoint g)
    (hd : Disjoint (s.biUnion f) (t.biUnion g)) (hu : s.biUnion f ∪ t.biUnion g = univ)
    (he : ∅ ∉ cross s f t g) (hi : ∀ u ∈ s, (f u).card = i) (hj : ∀ v ∈ t, (g v).card = j)
    (hb : a^i+a^j ≤ 1) (heq : a^i * side p s f ∅ = a^j * side p t g ∅) :
    Tested (cross s f t g) p a := by
  have h₀ := hp.le
  have h₁ : p ≤ 1 := by linarith
  have h₂ : a ≤ 1 := by linarith
  rw [tested_iff hp hp' he]
  intro A hA
  rw [cross_chance p _ hf hg hd hu,cross_chance p _ hf hg hd hu]
  by_cases hs : avoids s f A
  · by_cases ht : avoids t g A
    · exact (join_scale (side_nn h₀ h₁ _ _ _) (side_nn h₀ h₁ _ _ _) (pow_nonneg ha _)
        (pow_le_one₀ ha h₂)).trans (join_mono (half h₀ h₁ ha ha' hf hs) (half h₀ h₁ ha ha' hg ht)
          (side_le h₀ h₁ _ _ _) (side_le h₀ h₁ _ _ _))
    have hh (x y : ℝ) : join x y = join y x := by rw [join,join,mul_comm]
    rw [hh,hh (side p s f A)]
    apply survives h₀ h₁ ha ha' hf hd.symm hj ht hs
    linarith only [heq,mul_le_mul_of_nonneg_right hb (side_nn h₀ h₁ s f ∅)]
  apply survives h₀ h₁ ha ha' hg hd hi hs ((either.mp hA).resolve_left hs)
  linarith only [heq,mul_le_mul_of_nonneg_right hb (side_nn h₀ h₁ t g ∅)]

end
end Flagship.Containers.Test
