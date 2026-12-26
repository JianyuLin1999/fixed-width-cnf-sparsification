import HeavyAppend

/-!
# Pad the light projections to a common rank using nested unit sets
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}
variable {m d : ℕ}

def row (m d : ℕ) := Ico m (m+d)

theorem row_card (m d : ℕ) : (row m d).card = d := by simp [row]

theorem row_mono (m : ℕ) (ha : k ≤ d) : row m k ⊆ row m d := by
  intro v hv
  exact mem_Ico.mpr ⟨(mem_Ico.mp hv).1,lt_of_lt_of_le (mem_Ico.mp hv).2
    (Nat.add_le_add_left ha _)⟩

def pad (B : Finset ℕ) (m d : ℕ) (E : Finset ℕ) :=
  (E ∩ B) ∪ row m (d-(E ∩ B).card)

def nested (H : Graph ℕ) (B : Finset ℕ) (m d : ℕ) := H.image (pad B m d)

theorem nested_rank (hd : 1 ≤ d) (hl : ∀ E ∈ H, (E ∩ B).card ≤ d)
    (hb : Disjoint B (row m d)) : ranked (nested H B m d) (B ∪ row m d) d := by
  intro F hf
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
  have h := row_mono m (Nat.sub_le d (E ∩ B).card)
  have he : (pad B m d E).card = d := by
    rw [pad,card_union_of_disjoint (hb.mono inter_subset_right h),row_card,
      Nat.add_sub_of_le (hl E hE)]
  exact ⟨card_pos.mp (he.symm ▸ hd),union_subset_union inter_subset_right h,he.le⟩

theorem nested_price (hu : T ≤ 1) (hw : ∀ v, 0 < u v)
    (hb : Disjoint B (row m d)) (he : ∀ i ∈ B, u i = w i) (hf : ∀ i ∈ row m d, u i = 1)
    (hc : Costly H w T) (hr : Based (nested H B m d) (B ∪ row m d)) :
    Costly (nested H B m d) u T := by
  apply lower hw
  intro G hg
  have hp (F) (hF : F ∈ G) : (∏ i ∈ F, u i) = ∏ i ∈ F ∩ B, w i := by
    have h : (∏ i ∈ F \ B, u i) = 1 := by
      refine prod_eq_one fun i hi => hf i ?_
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact (mem_union.mp ((on_cover hr hg F hF).2 hi)).resolve_left hn
    have ha := prod_union (show Disjoint (F \ B) (F ∩ B) from
      disjoint_sdiff_self_right.symm.mono_right inter_subset_right) (f:=u)
    rw [sdiff_union_inter,h,one_mul] at ha
    exact ha.trans (prod_congr rfl fun i hi => he i (mem_inter.mp hi).2)
  by_cases h : ∃ F ∈ G, F ∩ B = ∅
  · obtain ⟨F,hF,hs⟩ := h
    refine hu.trans (le_trans ?_ (single_le_sum (f:=fun F => ∏ i ∈ F, u i)
      (fun _ _ => prod_nonneg (fun i _ => (hw i).le)) hF))
    rw [hp F hF,hs,prod_empty]
  let J := G.image (fun F => F ∩ B)
  have hj : Hits J H := by
    constructor
    · intro E hE
      obtain ⟨F,hF,hs⟩ := hg.1 _ (mem_image_of_mem (pad B m d) hE)
      refine ⟨_,mem_image_of_mem (fun F => F ∩ B) hF,?_⟩
      intro v hv
      obtain ⟨hi,hl⟩ := mem_inter.mp hv
      exact (mem_inter.mp ((mem_union.mp (hs hi)).resolve_right fun hh =>
        disjoint_left.mp hb hl (row_mono m (Nat.sub_le _ _) hh))).1
    intro F hf'
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf'
    exact nonempty_iff_ne_empty.mpr fun h₀ => h ⟨D,hd,h₀⟩
  refine (hc J hj).trans ?_
  unfold J Fragments.price
  refine (sum_image_le_of_nonneg ?_).trans (le_of_eq (sum_congr rfl fun F hF => (hp F hF).symm))
  intro F hF
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hF
  rw [←hp D hD]
  exact prod_nonneg fun i _ => (hw i).le

end
end Flagship.Containers.Routing.Precision.Heavy
