import RootCenter

/-!
# One shrinking round of the covering argument
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

def spacious (T X : Finset (Fin n)) (K c : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ X.card*(K+1) → denseArea (T \ S) K c

structure Batch (H G : Host n) (X Y U T : Finset (Fin n)) (K D : ℕ) (ω p : ℝ)
    (B₁ : Finset (Patch n)) : Prop where
  roster : Roster H G X Y K D ω p B₁
  roots : B₁.image Patch.root ⊆ U
  fill : ∀ b ∈ B₁, b.tail ⊆ T \ U

theorem Batch.add_patch (hb : Batch H G X Y U T K D ω p B₁) (he : SoundPatch H G X K ω p b₁)
    (ha : farFrom H D b₁.zone (Y ∪ B₁.biUnion Patch.zone))
    (hr : b₁.root ∈ U \ B₁.image Patch.root) (ht : b₁.tail ⊆ T \ (U ∪ B₁.biUnion Patch.site)) :
    Batch H G X Y U T K D ω p (insert b₁ B₁) := by
  have hd : Disjoint b₁.site (B₁.biUnion Patch.site) := by
    refine disjoint_left.mpr fun v hv h => ?_
    rcases b₁.by_root hv with rfl|hv'
    · obtain ⟨b,hb',hv'⟩ := mem_biUnion.mp h
      rcases b.by_root hv' with h|h
      · exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨b,hb',h.symm⟩)
      exact (mem_sdiff.mp (hb.fill b hb' h)).2 (mem_sdiff.mp hr).1
    exact (mem_sdiff.mp (ht hv')).2 (mem_union_right _ h)
  refine ⟨hb.roster.add_one he ha hd,?_,?_⟩
  · rw [image_insert];exact insert_subset (mem_sdiff.mp hr).1 hb.roots
  intro b h
  rcases mem_insert.mp h with rfl|h
  · exact ht.trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
  exact hb.fill _ h

theorem ReadyPatches.round (hr : ReadyPatches H X Δ K L D M ω p) (hg : against T K L M c ω p G)
    (hy : Y.card + U.card*K ≤ X.card * K) (hu : U ⊆ X) (ht : spacious T X K c) :
    ∃ B : Finset (Patch n), Batch H G X Y U T K D ω p B ∧
      ((U \ B.image Patch.root).card:ℝ)*ω ≤ U.card := by
  let Q := U.powerset.filter fun V => ∃ B : Finset (Patch n),
    Batch H G X Y U T K D ω p B ∧ B.image Patch.root = V
  have h₀ : ∅ ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),∅,
    ⟨Roster.empty ..,by simp,by simp⟩,by simp⟩
  obtain ⟨V,hv,hm⟩ := exists_max_image Q Finset.card ⟨_,h₀⟩
  obtain ⟨B,hb,rfl⟩ := (mem_filter.mp hv).2
  refine ⟨B,hb,?_⟩
  by_contra! h
  let S := U ∪ B.biUnion Patch.site
  let Y' := Y ∪ B.biUnion Patch.zone
  let U' := U \ B.image Patch.root
  have h₁ : B.card ≤ U.card := hb.roster.roots ▸ card_le_card hb.roots
  have h₂ : Y'.card ≤ X.card * K :=
    (card_union_le ..).trans ((Nat.add_le_add_left
      (hb.roster.zones.trans (Nat.mul_le_mul_right _ h₁)) _).trans hy)
  have h₃ : S.card ≤ U.card * (K+1) :=
    (card_union_le ..).trans ((Nat.add_le_add_left
      (hb.roster.sites.trans (Nat.mul_le_mul_right _ h₁)) _).trans (by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]))
  have h₄ : S.card ≤ M*U'.card := by
    refine h₃.trans ?_
    have h₅ := mul_le_mul_of_nonneg_right hr.shrink (Nat.cast_nonneg U'.card : (0:ℝ) ≤ U'.card)
    have hh : (U.card:ℝ) < U'.card*ω := h
    have h₆ : (U.card:ℝ)*(K+1) ≤ (M:ℝ)*U'.card := by
      linarith [mul_le_mul_of_nonneg_right hh.le (show (0:ℝ) ≤ K+1 by positivity)]
    exact_mod_cast h₆
  have h₇ : U'.Nonempty := by
    by_contra he
    change (U.card:ℝ) < U'.card*ω at h
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at h
    exact not_lt_of_ge (Nat.cast_nonneg _) h
  obtain ⟨b,he,ha,hb',hc⟩ := hr.next hg h₂ h₇ h₄
    (ht S (h₃.trans (Nat.mul_le_mul_right _ (card_le_card hu))))
  have h₈ := hb.add_patch he ha hb' hc
  have h₉ := hm _ (mem_filter.mpr ⟨mem_powerset.mpr h₈.roots,_,h₈,rfl⟩)
  rw [image_insert,card_insert_of_notMem (mem_sdiff.mp hb').2] at h₉
  omega

end
end Flagship.Containers.Routing.Universality.Pivot
