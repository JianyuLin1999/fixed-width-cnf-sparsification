import LeafNoSupply

/-!
# Disjoint edges constrain the scale parameter independently of rank overhead
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

abbrev Table (r n : ℕ) := Fin r × Fin n

def batches (r n : ℕ) : Graph (Table r n) := many {univ} univ

theorem has_batch {E : Finset (Table r n)} :
    E ∈ batches r n ↔ ∃ i : Fin n, line i (univ : Finset (Fin r)) = E := by
  simp [batches,many,sheet,eq_comm]

theorem batches_level (hr : 0 < r) (n : ℕ) :
    ranked (batches r n) univ r := by
  intro E he
  obtain ⟨i,rfl⟩ := has_batch.mp he
  have hs : (line i (univ : Finset (Fin r))).card = r := by simp [line]
  exact ⟨card_pos.mp (hs.symm ▸ hr),subset_univ _,hs.le⟩

theorem batches_heavy (hr : 0 < r) (n : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Heavy q (n*q^r) (batches r n) := by
  let W : Finset (Fin r) := univ
  have hW : W.card = r := by simp [W]
  have hr' : ranked {W} W r := by
    intro E he
    rw [mem_singleton.mp he]
    exact ⟨card_pos.mp (by omega),Subset.rfl,hW.le⟩
  have ho : Heavy q (q^r) {W} := by
    intro G hg
    obtain ⟨F,hf,hF⟩ := hg.1 W (mem_singleton_self _)
    rw [bill_sum]
    refine (pow_le_pow_of_le_one hq hu ((card_le_card hF).trans hW.le)).trans ?_
    exact single_le_sum (f := fun X => q^X.card) (fun X _ => by positivity) hf
  simpa [batches,W] using many_heavy hr' (univ : Finset (Fin n)) hq ho

def full (E : Finset (Table r n)) : Finset (Fin n) :=
  univ.filter fun i => line i (univ : Finset (Fin r)) ⊆ E

theorem count_full {E : Finset (Table r n)} (hr : 0 < r)
    (hh : ∀ I, Legal (batches r n) I → h ≤ (E \ I).card) :
    h ≤ (full E).card := by
  let z : Fin r := ⟨0,hr⟩
  let X := (full E).image fun i => (z,i)
  have hi : Legal (batches r n) (E \ X) := by
    intro F hf hu
    obtain ⟨i,rfl⟩ := has_batch.mp hf
    have hm : i ∈ full E := mem_filter.mpr ⟨mem_univ _,hu.trans sdiff_subset⟩
    exact (mem_sdiff.mp (hu ((in_copy (z := (z,i))).mpr ⟨mem_univ _,rfl⟩))).2
      (mem_image_of_mem (fun j => (z,j)) hm)
  have he : E \ (E \ X) ⊆ X := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h' => hb (mem_sdiff.mpr ⟨ha,h'⟩)
  exact (hh _ hi).trans ((card_le_card he).trans card_image_le)

def batchUnion (r : ℕ) (U : Finset (Fin n)) : Finset (Table r n) := univ ×ˢ U

theorem batch_sum (hr : 0 < r) (hh : 0 < h) {A : Graph (Table r n)}
    (hs : Resists (batches r n) A h) (ha : Heavy q ((1/2:ℝ)^h) A)
    (hq : 0 ≤ q) :
    (1/2:ℝ)^h ≤ n.choose h * (q^r)^h := by
  let Z := powersetCard h (univ : Finset (Fin n))
  let F := Z.image (batchUnion r)
  have hu : (1/2:ℝ)^h ≤ bill q F := by
    apply pay ha hq
    · intro E he
      obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr
        (count_full hr (h := h) (E := E) fun I hI => hs _ hI E he)
      obtain ⟨hl,hc⟩ := mem_powersetCard.mp hU
      refine ⟨batchUnion r U,mem_image_of_mem _ (mem_powersetCard.mpr
        ⟨subset_univ _,hc⟩),?_⟩
      intro v hv
      have hm := (mem_filter.mp (hl (mem_product.mp hv).2)).2
      exact hm (in_copy.mpr ⟨mem_univ _,rfl⟩)
    · intro E he
      obtain ⟨U,hU,rfl⟩ := mem_image.mp he
      apply card_pos.mp
      rw [batchUnion,card_product,card_univ,Fintype.card_fin,(mem_powersetCard.mp hU).2]
      exact Nat.mul_pos hr hh
  rw [bill_sum] at hu
  refine hu.trans ?_
  unfold F
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  have hc : Z.card = n.choose h := by simp [Z]
  calc
    _ = ∑ _ ∈ Z, (q^r)^h := by
      apply sum_congr rfl
      intro U hU
      rw [batchUnion,card_product,card_univ,Fintype.card_fin,
        (mem_powersetCard.mp hU).2,pow_mul]
    _ ≤ _ := by rw [sum_const,hc,nsmul_eq_mul]

end
end Flagship.Containers.Routing.Leaves
