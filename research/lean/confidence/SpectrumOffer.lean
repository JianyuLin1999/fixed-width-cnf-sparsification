import SpectrumMixed

/-!
# Tests with a common center factor
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def Strike (E S : Finset V) : Prop := ∃ v ∈ E, v ∈ S

def Offer (w : V → ℝ) (P : Finset V → Prop) (a : ℝ) : Prop :=
  ∃ G : Graph V, Fragments.price w G ≤ a ∧ ∀ E, P E → ∃ F ∈ G, F ⊆ E

variable {P Q : Finset V → Prop}

omit [DecidableEq V] in
theorem Offer.restrict (h : Offer w P a) (hsub : ∀ E, Q E → P E) (hab : a ≤ b) :
    Offer w Q b := by
  obtain ⟨G,hg,hp⟩ := h
  exact ⟨G,hg.trans hab,fun E he => hp E (hsub E he)⟩

omit [DecidableEq V] in
theorem one_offer (w : V → ℝ) (P : Finset V → Prop) : Offer w P 1 :=
  ⟨{∅},by simp [Fragments.price],fun E _ => ⟨∅,mem_singleton_self _,empty_subset _⟩⟩

theorem sites_offer (w : V → ℝ) (S : Finset V) :
    Offer w (fun E => Strike E S) (mass w S) := by
  refine ⟨singles S,(sites_price _ _).le,?_⟩
  rintro E ⟨v,hv,hv'⟩
  exact ⟨{v},mem_image_of_mem _ hv',singleton_subset_iff.mpr hv⟩

theorem Offer.factor (hw : ∀ v, 0 < w v) (h : Offer w P a) (hs : S ⊆ B) :
    ∃ G : Graph V, Fragments.price w G ≤ mass w S * a ∧ (∀ F ∈ G, F.Nonempty) ∧
      ∀ E, Strike E S → P (E \ B) → ∃ F ∈ G, F ⊆ E := by
  obtain ⟨G,hg,hp⟩ := h
  let J (v : V) := G.filter fun F => v ∉ F
  let f (v : V) := (J v).image (insert v)
  refine ⟨S.biUnion f,?_,?_,?_⟩
  · refine (union_cost hw S f).trans ?_
    unfold mass
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    have h₁ : Fragments.price w (J v) ≤ Fragments.price w G :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun u _ => (hw u).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁.trans hg) (hw v).le)
    unfold f Fragments.price
    refine (sum_image_le_of_nonneg (fun _ _ => prod_nonneg (fun u _ => (hw u).le))).trans ?_
    rw [mul_sum]
    exact (sum_congr rfl fun F hf => prod_insert (mem_filter.mp hf).2).le
  · intro F hf
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hf
    obtain ⟨U,_,rfl⟩ := mem_image.mp hv
    exact insert_nonempty _ _
  · rintro E ⟨v,hv,hv'⟩ hE
    obtain ⟨F,hf,hsub⟩ := hp _ hE
    have h₁ : F ∈ J v := mem_filter.mpr ⟨hf,fun h => (mem_sdiff.mp (hsub h)).2 (hs hv')⟩
    exact ⟨insert v F,mem_biUnion.mpr ⟨v,hv',mem_image_of_mem _ h₁⟩,
      insert_subset hv (hsub.trans sdiff_subset)⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
