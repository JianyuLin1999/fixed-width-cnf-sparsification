import FaceTest
import ProbeRates

/-!
# Recovering a region by penalized maximization

The decoder maximizes a single score over unions of proper-face tests.
Inserting one test bounds the residual on its uncovered part. No refinement
algorithm or table of cell means is needed.
-/
namespace Typical.Face
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k m : ℕ} {a θ : ℝ} {H D R Q : Graph n k}

theorem inter_test {Q T : Graph n k} (hq : Q ∈ tests n k) (ht : T ∈ tests n k) :
    Q ∩ T ∈ tests n k := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hq
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
  refine mem_image.mpr ⟨A ∪ B,mem_powerset.mpr (union_subset (mem_powerset.mp ha)
    (mem_powerset.mp hb)),?_⟩
  ext e
  simp only [avoid,mem_filter,mem_univ,true_and,mem_inter,mem_union]
  grind

def joinTests (F : Finset (Graph n k)) := F.biUnion id

def regions (n k m : ℕ) : Finset (Graph n k) :=
  ((tests n k).powerset.filter (fun F => F.card ≤ m)).image joinTests

theorem mem_regions {F : Finset (Graph n k)} (hf : F ⊆ tests n k) (hm : F.card ≤ m) :
    joinTests F ∈ regions n k m :=
  mem_image.mpr ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hf,hm⟩,rfl⟩

theorem inter_region (hq : Q ∈ tests n k) (hr : R ∈ regions n k m) :
    Q ∩ R ∈ regions n k m := by
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hr
  obtain ⟨hs,hc⟩ := mem_filter.mp hf
  let F' := F.image (fun T => Q ∩ T)
  have hf' : F' ⊆ tests n k := by
    intro S hS
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hS
    exact inter_test hq (mem_powerset.mp hs ht)
  have hid : Q ∩ joinTests F = joinTests F' := by
    ext x
    simp [joinTests,F',and_assoc,and_comm]
  rw [hid]
  exact mem_regions hf' (card_image_le.trans hc)

theorem regions_card (n k m : ℕ) :
    (regions n k m).card ≤ 2^(((faces n k).card+1)*m) := by
  induction m with
  | zero =>
    have hs : regions n k 0 ⊆ {∅} := by
      intro R hR
      obtain ⟨F,hf,rfl⟩ := mem_image.mp hR
      have he : F = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp hf).2)
      simp [he,joinTests]
    simpa using card_le_card hs
  | succ m ih =>
    let Q := insert (∅ : Graph n k) (tests n k)
    have hq : Q.card ≤ 2^((faces n k).card+1) := by
      apply (card_insert_le _ _).trans
      rw [pow_succ]
      have hl : 0 < 2^(faces n k).card := by positivity
      have := tests_card n k
      omega
    have hs : regions n k (m+1) ⊆
        (Q ×ˢ regions n k m).image (fun x => x.1 ∪ x.2) := by
      intro R hR
      obtain ⟨F,hf,rfl⟩ := mem_image.mp hR
      obtain ⟨hb,hc⟩ := mem_filter.mp hf
      by_cases he : F = ∅
      · exact mem_image.mpr ⟨(∅,joinTests F),mem_product.mpr
          ⟨mem_insert_self _ _,mem_regions (mem_powerset.mp hb) (by simp [he])⟩, by simp⟩
      obtain ⟨S,hs⟩ := nonempty_iff_ne_empty.mpr he
      have hr : joinTests (F.erase S) ∈ regions n k m :=
        mem_regions ((erase_subset _ _).trans (mem_powerset.mp hb)) (by rw [card_erase_of_mem hs]; omega)
      refine mem_image.mpr ⟨(S,joinTests (F.erase S)),mem_product.mpr
        ⟨mem_insert_of_mem (mem_powerset.mp hb hs),hr⟩,?_⟩
      change S ∪ joinTests (F.erase S) = joinTests F
      simpa [joinTests,biUnion_insert] using
        (congrArg joinTests (insert_erase hs))
    apply (card_le_card hs).trans
    apply card_image_le.trans
    rw [card_product,Nat.mul_succ,pow_add,mul_comm (2^(_*m))]
    exact Nat.mul_le_mul hq ih

/-- Uniformly many bits in any region, up to an additive error. -/
def Balanced (H : Graph n k) (m : ℕ) (θ : ℝ) : Prop :=
  ∀ R ∈ regions n k m, ((H ∩ R).card:ℝ) ≤ (R.card:ℝ)/2 + θ*n.choose k

def score (D : Graph n k) (a θ : ℝ) (F : Finset (Graph n k)) : ℝ :=
  ((D ∩ joinTests F).card:ℝ) - a * (joinTests F).card - (F.card:ℝ) * θ * n.choose k

def chosen (D : Graph n k) (a θ : ℝ) : Finset (Graph n k) :=
  Classical.choose (exists_max_image (tests n k).powerset (score D a θ)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩)

def region (a θ : ℝ) (D : Graph n k) := joinTests (chosen D a θ)

theorem chosen_spec (D : Graph n k) (a θ : ℝ) :
    chosen D a θ ∈ (tests n k).powerset ∧
      ∀ F ∈ (tests n k).powerset, score D a θ F ≤ score D a θ (chosen D a θ) :=
  Classical.choose_spec (exists_max_image (tests n k).powerset (score D a θ)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩)

theorem gains (D : Graph n k) (a θ : ℝ) :
    a * (region a θ D).card + ((chosen D a θ).card:ℝ) * θ * n.choose k ≤
      ((D ∩ region a θ D).card:ℝ) := by
  have hh := (chosen_spec D a θ).2 ∅ (mem_powerset.mpr (empty_subset _))
  have he : score D a θ ∅ = 0 := by simp [score,joinTests]
  rw [he,score] at hh
  unfold region
  linarith

theorem region_small (D : Graph n k) (hn : k ≤ n) (ha : 0 ≤ a) (ht : 0 < θ) :
    region a θ D ∈ regions n k ⌊1/θ⌋₊ := by
  have hh := gains D a θ
  have hv : (0:ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hu : ((D ∩ region a θ D).card:ℝ) ≤ n.choose k :=
    Nat.cast_le.mpr ((card_le_univ _).trans_eq (edge_count n k))
  refine mem_regions (mem_powerset.mp (chosen_spec _ _ _).1) (Nat.le_floor ?_)
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ hv
  linarith [mul_nonneg ha (Nat.cast_nonneg (region a θ D).card (α:=ℝ))]

theorem union_size {E : Type*} [DecidableEq E] (A B : Finset E) :
    ((A ∪ B).card:ℝ) = ((A \ B).card:ℝ) + B.card := by
  have he : A ∪ B = (A \ B) ∪ B := by ext; simp
  rw [he,card_union_of_disjoint disjoint_sdiff_self_left,Nat.cast_add]

theorem uncovered (D : Graph n k) (a : ℝ) (ht : 0 ≤ θ) (hq : Q ∈ tests n k) :
    ((D ∩ (Q \ region a θ D)).card:ℝ) ≤
      a * (Q \ region a θ D).card + θ*n.choose k := by
  let F := chosen D a θ
  have hh : score D a θ (insert Q F) ≤ score D a θ F :=
    (chosen_spec D a θ).2 _ (mem_powerset.mpr
      (insert_subset hq (mem_powerset.mp (chosen_spec _ _ _).1)))
  have he : joinTests (insert Q F) = Q ∪ region a θ D := by
    simp [joinTests,region,F]
  have hdiff : (D ∩ Q) \ (D ∩ region a θ D) = D ∩ (Q \ region a θ D) := by
    ext; simp; tauto
  have hle : ((insert Q F).card:ℝ) ≤ F.card + (1:ℝ) := by exact_mod_cast card_insert_le Q F
  have hlo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle ht) (Nat.cast_nonneg (n.choose k) (α:=ℝ))
  unfold score at hh
  rw [he,inter_union_distrib_left,union_size,union_size,hdiff] at hh
  change _ ≤ ((D ∩ region a θ D).card:ℝ) - a * (region a θ D).card -
    (F.card:ℝ) * θ * n.choose k at hh
  linarith

end
end Typical.Face
