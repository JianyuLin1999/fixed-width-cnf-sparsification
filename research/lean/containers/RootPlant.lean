import RootRate

/-!
# Adding a fresh root preserves nesting and multiplies the price
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def plant (v : V) (H : Graph V) := H.image (fun E => insert v E)

theorem plant_at (v : V) (H : Graph V) : ∀ E ∈ plant v H, v ∈ E := by
  intro E he
  obtain ⟨F,_,rfl⟩ := mem_image.mp he
  exact mem_insert_self _ _

theorem plant_rank (h : ranked H W r) (v : V) :
    ranked (plant v H) (insert v W) (r+1) := by
  intro E he
  obtain ⟨E,hE,rfl⟩ := mem_image.mp he
  exact ⟨insert_nonempty ..,insert_subset_insert _ (h E hE).2.1,
    (card_insert_le ..).trans (Nat.add_le_add_right (h E hE).2.2 _)⟩

theorem plant_link (h : Based H W) (hv : v ∉ W) : spokes (plant v H) v = H := by
  ext E
  constructor
  · intro he
    obtain ⟨F,hf,rfl⟩ := mem_image.mp he
    obtain ⟨G,hg,rfl⟩ := mem_image.mp hf
    rwa [erase_insert (show v ∉ G from fun hh => hv ((h _ hg).2 hh))]
  · intro he
    exact mem_image.mpr ⟨insert v E,mem_image_of_mem _ he,
      erase_insert (show v ∉ E from fun hh => hv ((h _ he).2 hh))⟩

theorem Nested.plant (h : Nested H) (v : V) : Nested (Shadow.plant v H) := by
  intro E he F hf G hg _ _
  obtain ⟨E,hE,rfl⟩ := mem_image.mp he
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
  obtain ⟨G,hG,rfl⟩ := mem_image.mp hg
  have he (T : Finset V) : insert v E ∩ insert v T = insert v (E ∩ T) := by
    ext
    simp
    tauto
  rw [he,he]
  by_cases h₁ : (E ∩ F).Nonempty
  · by_cases h₂ : (E ∩ G).Nonempty
    · exact (h E hE F hF G hG h₁ h₂).imp (insert_subset_insert _) (insert_subset_insert _)
    right
    rw [not_nonempty_iff_eq_empty.mp h₂]
    exact insert_subset_insert _ (empty_subset _)
  left
  rw [not_nonempty_iff_eq_empty.mp h₁]
  exact insert_subset_insert _ (empty_subset _)

theorem plant_loss (h : ranked H W r) (hv : v ∉ W) (ha : 0 ≤ a) :
    loss (odds a) (plant v H) (insert v W) = jointLoss a (loss (odds a) H W) := by
  have hm := plant_link h.base hv
  have he : ∅ ∉ spokes (plant v H) v := by
    rw [hm]
    exact fun he => (h ∅ he).1.ne_empty rfl
  rw [common_loss ha (plant_rank h v).base (mem_insert_self ..) (plant_at v H) he,hm,
    erase_insert hv]

end Shadow

end
end Flagship.Containers.Routing
