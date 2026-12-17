import ShortLists
import Charge

/-!
# The graph sieve propagates a bounded list down exceptional one-vertex links
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
variable {L : ℕ} {Δ : ℝ}

theorem merge_lists {ι : Type*} (I : Finset ι) (U : ι → Finset (Point n))
    (h : ∀ v ∈ I, Listed m K D (U v)) :
    ∃ F : Finset (Point n), Survival.Uniform F m ∧ F.card ≤ I.card*K ∧
      ∀ v ∈ I, ((Survival.avoids (U v) F).card:ℝ) ≤ D := by
  unfold Listed at h
  choose! G hg hk hd using h
  refine ⟨I.biUnion G,?_,?_,?_⟩
  · intro E he
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp he
    exact hg _ hv E hm
  · apply card_biUnion_le.trans
    simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ hk
  intro v hv
  apply le_trans _ (hd v hv)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro Y hy
  obtain ⟨hu,hf⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hu,Survival.free_sub (subset_biUnion_of_mem G hv) hf⟩

theorem list_sieve (hr : R ∈ Face.regions n 2 s) (hd : (R.card:ℝ) ≤ d*n.choose 2)
    (hh : Uniform t s x d (T/2) Δ H) (hl : B.card ≤ L)
    (hv : (B.card:ℝ)*D ≤ T/2)
    (hs : ∀ v ∈ B, Listed m K D (through (family H X R t x) {v}))
    (hp : ∀ E ∈ sets n 2, Disjoint E B →
      ((through (family H X R t x) E).card:ℝ) ≤ Δ) (hΔ : 0 ≤ Δ) :
    Listed m (L*K) T (family H X R t x) := by
  let S := family H X R t x
  obtain ⟨F,hf,hk,hF⟩ := merge_lists B (fun v => through S {v}) hs
  refine ⟨F,hf,hk.trans (Nat.mul_le_mul_right _ hl),?_⟩
  have hu : Survival.avoids S F ⊆ family H X R t x := filter_subset _ _
  apply sieve_subset hu hr hd hh hv _ _ hΔ
  · intro v hv
    apply le_trans _ (hF v hv)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro Y hy
    obtain ⟨hm,he⟩ := mem_filter.mp hy
    obtain ⟨hs,hf⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,he⟩,hf⟩
  intro E he hd
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (hp E he hd)

def ListBounds (i h : ℕ) (γ a d : ℝ) : Prop :=
  ∃ x : ℝ, 0 < x ∧ ∃ K : ℕ, ∀ s : ℕ, WHP 2 fun n H =>
    ∀ X ∈ layer i H, ∀ R ∈ Face.regions n 2 s, (R.card:ℝ) ≤ d/4^i*n.choose 2 →
      Listed h K (fee i γ a n) (family H X R (length γ i n) x)

theorem zero_list (i : ℕ) (γ a d : ℝ) : ListBounds i 0 γ a d := by
  refine ⟨1,one_pos,1,?_⟩
  intro s
  apply (smooth_whp zero_lt_one).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn H _ X _ R _ _
  exact base_list _ (fee_pos _ _ _ hn).le

end
end Typical.Links
