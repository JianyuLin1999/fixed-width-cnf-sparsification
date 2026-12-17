import BlockMean
import ProbeRates

/-!
# Extensions of two partial vertex sets

The old vertex sets need not span cliques. An extension is responsible
only for the edges touching its new vertices. This convention makes the
pair calculation independent of the edge between the two tested children.
-/
namespace Typical.Extensions
open Finset Blocks Induced
open scoped Classical
noncomputable section
variable {n k i j p t : ℕ} {X Y U T : Point n} {H : Graph n k} {v w : Fin n}

def fresh (k : ℕ) (X U : Point n) := edges n k (X ∪ U) \ edges n k X

theorem mem_fresh {e : Edge n k} : e ∈ fresh k X U ↔ e.val ⊆ X ∪ U ∧ ¬ e.val ⊆ X := by
  simp [fresh,edges]

theorem fresh_card (k : ℕ) (hd : Disjoint X U) :
    (fresh k X U).card = (X.card+U.card).choose k - X.card.choose k := by
  rw [fresh,card_sdiff_of_subset (edges_mono subset_union_left),
    edges_card,edges_card,card_union_of_disjoint hd]

theorem fresh_mono (hs : X ⊆ Y) (hd : Disjoint Y U) : fresh k X U ⊆ fresh k Y U := by
  intro e he
  obtain ⟨hu,hx⟩ := mem_fresh.mp he
  refine mem_fresh.mpr ⟨hu.trans (union_subset_union hs Subset.rfl),fun h => hx ?_⟩
  intro x hx
  exact (mem_union.mp (hu hx)).resolve_right (disjoint_left.mp hd (h hx))

theorem fresh_split (k : ℕ) (X U T : Point n) :
    fresh k X (U ∪ T) = fresh k X U ∪ fresh k (X ∪ U) T := by
  rw [fresh,fresh,fresh,← union_assoc,union_comm _ (edges _ _ _ \ _),
    sdiff_union_sdiff_cancel (edges_mono subset_union_left) (edges_mono subset_union_left)]

def grows (H : Graph n k) (X : Point n) (p : ℕ) :=
  (sets n p).filter fun U => Disjoint X U ∧ fresh k X U ⊆ H

def joint (H : Graph n k) (X Y : Point n) (p : ℕ) := grows H X p ∩ grows H Y p

def nexts (H : Graph n k) (X : Point n) :=
  univ.filter fun v => v ∉ X ∧ fresh k X {v} ⊆ H

def both (H : Graph n k) (X Y : Point n) := nexts H X ∩ nexts H Y

@[simp] theorem mem_grows : U ∈ grows H X p ↔
    U.card = p ∧ Disjoint X U ∧ fresh k X U ⊆ H := by simp [grows]

@[simp] theorem mem_nexts : v ∈ nexts H X ↔ v ∉ X ∧ fresh k X {v} ⊆ H := by
  simp [nexts]

@[simp] theorem mem_joint : U ∈ joint H X Y p ↔ U ∈ grows H X p ∧ U ∈ grows H Y p :=
  mem_inter

@[simp] theorem mem_both : v ∈ both H X Y ↔ v ∈ nexts H X ∧ v ∈ nexts H Y :=
  mem_inter

@[simp] theorem grows_empty (hk : 0 < k) (H : Graph n k) (p : ℕ) :
    grows H ∅ p = layer p H := by
  have he : edges n k ∅ = ∅ := card_eq_zero.mp (by rw [edges_card,card_empty,Nat.choose_eq_zero_of_lt hk])
  ext U
  simp [fresh,he,layer,solutions,and_comm]

@[simp] theorem grows_zero (H : Graph n k) (X : Point n) : grows H X 0 = {∅} := by
  ext U
  simp [fresh]
  exact fun h => by simp [h]

theorem grows_anti (hs : X ⊆ Y) : grows H Y p ⊆ grows H X p := by
  intro U hu
  obtain ⟨hc,hd,hf⟩ := mem_grows.mp hu
  exact mem_grows.mpr ⟨hc,hd.mono_left hs,(fresh_mono hs hd).trans hf⟩

theorem grows_split (H : Graph n k) (X : Point n) (p t : ℕ) (U T : Point n) :
    U ∈ grows H X p ∧ T ∈ grows H (X ∪ U) t ↔
    Disjoint U T ∧ U.card = p ∧ U ∪ T ∈ grows H X (p+t) := by
  simp only [mem_grows,disjoint_union_left,disjoint_union_right,fresh_split,union_subset_iff]
  constructor
  · rintro ⟨⟨hu,hd,hf⟩,ht,⟨hx,hut⟩,hy⟩
    exact ⟨hut,hu,by rw [card_union_of_disjoint hut,hu,ht],⟨hd,hx⟩,hf,hy⟩
  · rintro ⟨hut,hu,hc,⟨hd,hx⟩,hf,hy⟩
    rw [card_union_of_disjoint hut,hu] at hc
    exact ⟨⟨hu,hd,hf⟩,by omega,⟨hx,hut⟩,hy⟩

theorem joint_split (H : Graph n k) (X Y : Point n) (p t : ℕ) (U T : Point n) :
    U ∈ joint H X Y p ∧ T ∈ joint H (X ∪ U) (Y ∪ U) t ↔
    Disjoint U T ∧ U.card = p ∧ U ∪ T ∈ joint H X Y (p+t) := by
  simp only [mem_joint]
  have hx := grows_split H X p t U T
  have hy := grows_split H Y p t U T
  constructor
  · rintro ⟨⟨hu,hv⟩,ht,hs⟩
    obtain ⟨hd,hc,hw⟩ := hx.mp ⟨hu,ht⟩
    exact ⟨hd,hc,hw,(hy.mp ⟨hv,hs⟩).2.2⟩
  · rintro ⟨hd,hc,hw,hz⟩
    obtain ⟨hu,ht⟩ := hx.mpr ⟨hd,hc,hw⟩
    obtain ⟨hv,hs⟩ := hy.mpr ⟨hd,hc,hz⟩
    exact ⟨⟨hu,hv⟩,ht,hs⟩

theorem one_joint (H : Graph n k) (X Y : Point n) :
    joint H X Y 1 = (both H X Y).image (fun v => {v}) := by
  ext U
  by_cases h : U.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h
    simp
  · rw [mem_joint,mem_grows,mem_image]
    exact iff_of_false (fun ht => h ht.1.1)
      (by rintro ⟨v,_,rfl⟩; simp at h)

theorem joint_zero (H : Graph n k) (X Y : Point n) : joint H X Y 0 = {∅} := by
  simp [joint]

@[simp] theorem joint_self (H : Graph n k) (X : Point n) (p : ℕ) :
    joint H X X p = grows H X p := by simp [joint]

@[simp] theorem both_self (H : Graph n k) (X : Point n) :
    both H X X = nexts H X := by simp [both]

/-- Splitting off the first vertex, with every possible choice of the first one. -/
theorem sum_first (H : Graph n k) (X Y : Point n) (t : ℕ) (f : Point n → ℝ) :
    ((t:ℝ)+1) * ∑ W ∈ joint H X Y (t+1), f W =
      ∑ v ∈ both H X Y, ∑ T ∈ joint H (insert v X) (insert v Y) t, f (insert v T) := by
  rw [Nat.add_comm t 1]
  have h := sum_split (joint_split H X Y 1 t) (fun U T => f (U ∪ T))
  have he (W : Point n) (hw : W ∈ joint H X Y (1+t)) :
      ∑ U ∈ W.powersetCard 1, f (U ∪ (W \ U)) = ((t:ℝ)+1) * f W := by
    rw [sum_congr rfl (show ∀ U ∈ W.powersetCard 1, f (U ∪ (W \ U)) = f W from
      fun _ hu => congrArg f (union_sdiff_of_subset (mem_powersetCard.mp hu).1)),
      sum_const,card_powersetCard,Nat.choose_one_right,nsmul_eq_mul,
      (mem_grows.mp (mem_joint.mp hw).1).1]
    push_cast
    rw [add_comm 1]
  rw [sum_congr rfl he,← mul_sum,one_joint,sum_image (singleton_injective.injOn)] at h
  simpa only [union_singleton,singleton_union] using h

theorem card_first (H : Graph n k) (X Y : Point n) (t : ℕ) :
    ((t:ℝ)+1) * (joint H X Y (t+1)).card =
      ∑ v ∈ both H X Y, ((joint H (insert v X) (insert v Y) t).card:ℝ) := by
  simpa using sum_first H X Y t (fun _ => 1)

end
end Typical.Extensions
