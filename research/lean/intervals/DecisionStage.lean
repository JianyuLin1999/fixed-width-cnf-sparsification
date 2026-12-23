import DecisionCompose

/-!
# Applying a local estimate with a previously fixed fingerprint
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

variable {P : Finset V → Prop} {cost : Finset V → ℝ}
variable {Q R : Finset V → Finset V → Prop}
variable {A B U : Finset V} {a b : ℝ}

def Ready (H : Graph V) (q δ : ℝ) (S C : Finset V) : Prop :=
  ∀ B ⊆ C \ S, Costs q δ (residual H S B) B

theorem erase_fixed (h : T ⊆ C \ S) : (S ∪ T) \ S = T := by
  ext v
  simp only [mem_sdiff,mem_union]
  exact ⟨fun hv => hv.1.resolve_left hv.2,
    fun hv => ⟨Or.inr hv,(mem_sdiff.mp (h hv)).2⟩⟩

theorem Hereditary.ready (hs : S ⊆ C) (h : Hereditary H q δ S C) : Ready H q δ S C := by
  intro B hb
  have hd : Disjoint S B := disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp (hb hu)).2 ht
  have he := erase_fixed hb
  obtain ⟨G,hg,hu,hp⟩ := h (S ∪ B) (union_subset hs (hb.trans sdiff_subset))
  rw [he] at hu hp
  refine ⟨G,⟨?_,?_⟩,hp⟩
  · intro E he'
    obtain ⟨U,hU,rfl⟩ := mem_image.mp he'
    obtain ⟨F,hF,hs'⟩ := hg.1 _ hU
    exact ⟨F,hF,fun v hv => mem_sdiff.mpr ⟨hs' hv,disjoint_right.mp hd ((hu F hF).2 hv)⟩⟩
  · intro F hf
    obtain ⟨hn,U,hU,hs'⟩ := hg.2 _ hf
    exact ⟨hn,U \ S,mem_image_of_mem _ hU,
      fun v hv => mem_sdiff.mpr ⟨hs' hv,disjoint_right.mp hd ((hu F hf).2 hv)⟩⟩

theorem restrict (H : Graph V) (S : Finset V) (h : B ⊆ U) :
    induced (residual H S U) B = residual H S B := by
  ext F
  constructor
  · intro hf
    obtain ⟨hm,hu⟩ := mem_filter.mp hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨E,mem_filter.mpr ⟨(mem_filter.mp he).1,cut.mp hu⟩,rfl⟩
  · intro hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    obtain ⟨hm,hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image.mpr
      ⟨E,mem_filter.mpr ⟨hm,hb.trans (union_subset_union_right h)⟩,rfl⟩,cut.mpr hb⟩

theorem progress (hs : S ⊆ C) (hd : 0 < δ) (ha : 0 ≤ a)
    (h : ¬ Ready H q δ S C) (hc : Hereditary (residual H S (C \ S)) q δ T A)
    (hu : A ⊆ C \ S)
    (hl : δ*(1+a)*T.card ≤ (b-δ)*a * (((C \ S).card:ℝ) - A.card)) :
    S ∪ A ⊂ C := by
  refine ⟨union_subset hs (hu.trans sdiff_subset),fun he => h ?_⟩
  have he' : A = C \ S := Subset.antisymm hu (cut.mpr he)
  subst A
  rw [sub_self,mul_zero] at hl
  have hz : T = ∅ := by
    by_contra ne
    have hp : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    exact hl.not_gt (by positivity)
  subst T
  intro B hB
  obtain ⟨G,hg,_,hp⟩ := hc _ hB
  rw [restrict H S hB] at hg
  rw [sdiff_empty] at hp
  exact ⟨G,hg,hp⟩

end Decision
end
end Flagship.Containers.Routing
