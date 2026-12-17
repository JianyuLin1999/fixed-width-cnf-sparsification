import QuotaTheorem
import ScopedPrice

/-!
# Count conditions survive sections and yield fingerprints
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

theorem Model.sectional (hm : Model H U π d) (hu : S ∪ W ⊆ U)
    (hsw : Disjoint S W) (hs : Legal H S) :
    Model (residual H S W) W π d := by
  constructor
  · intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    obtain ⟨he',hw⟩ := mem_filter.mp he
    exact ⟨sdiff_nonempty.mpr (hs E he'),cut.mpr hw⟩
  · intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    exact (card_le_card (image_subset_image sdiff_subset)).trans
      (hm.few _ (mem_filter.mp he).1)
  · intro F hf X hx h hl
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    apply hm.full _ (mem_filter.mp he).1 (S ∪ X) ((union_subset_union_right hx).trans hu)
      _ ((residual_legal hx).mp hl)
    intro o
    have hdis : Disjoint (part π S o) (part π X o) :=
      disjoint_of_subset_left (filter_subset _ _)
        (disjoint_of_subset_right ((filter_subset _ _).trans hx) hsw)
    have hall : E ⊆ S ∪ (E \ S) := by
      intro v hv
      by_cases hv' : v ∈ S
      · exact mem_union_left _ hv'
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hv'⟩)
    refine (card_le_card (part_mono hall π o)).trans ?_
    rw [show part π (S ∪ X) o = part π S o ∪ part π X o from filter_union _ _ _,card_union_of_disjoint hdis,
      show part π (S ∪ (E \ S)) o = _ from filter_union _ _ _]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (h o) _)

theorem sections (hm : Model H U π d) (hd : 1 ≤ d) (hq : 0 < q)
    (hu : 1024*d*q ≤ 1) : SectionPrice H U (1024*d*q) q 4 := by
  intro S W hw hsw hs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < 1024*d*q := by positivity
  have hr := hm.sectional hw hsw hs
  obtain ⟨G,hg,he⟩ := intensity hr hd le_rfl hp hu hq (by norm_num)
  obtain ⟨hp',hlog⟩ := log_okay (fun E h => (hr.based E h).1) hp.le W
  have hi := (Real.log_le_iff_le_exp hp').mpr he
  rw [hlog,neg_le_neg_iff,mul_div_cancel_right₀ _ hq.ne'] at hi
  refine ⟨G,hg,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*q by positivity))
  exact le_of_eq (by ring)

theorem maps (hm : Model H U π d) (hd : 1 ≤ d) (hq : 0 < q)
    (hδ : 0 < δ) (hu : δ ≤ 1) :
    Maps H U q δ (4096*d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [show 4096*(d:ℝ) = 4*(1024*d) by ring]
  exact section_maps (by positivity) (by linarith) hq hδ
    (fun h => sections hm hd hq (by linarith))

end
end Flagship.Containers.Routing.Profile
