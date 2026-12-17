import RetentionRate

/-!
# Identifying the original positive clauses inside a signed representation
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


open Flagship.Projected
variable {Y : Type} {f : V → Y} {U : Finset V} {Z : Finset (Finset V)}

def copyClause (f : V → Y) (U : Finset V) : Clause Y := U.image (fun v => (f v,true))

def replica [Fintype V] (k : ℕ) (Z : Finset (Finset V)) (f : V → Y) :=
  (forbidden k Z).image (copyClause f)

def alternatives [Fintype V] (k : ℕ) (Z : Finset (Finset V)) (f : V → Y) (F : CNF Y) :=
  F.filter fun C => k < C.card ∨ C ∈ replica k Z f

theorem copy_size (hf : Function.Injective f) (U : Finset V) :
    (copyClause f U).card = U.card :=
  card_image_of_injective _ (fun _ _ h => hf (congrArg Prod.fst h))

theorem copy_inj (hf : Function.Injective f) : Function.Injective (copyClause f) := by
  intro U U' h
  ext v
  have he := Finset.ext_iff.mp h (f v,true)
  simpa [copyClause,hf.eq_iff] using he

theorem replica_size [Fintype V] (hf : Function.Injective f) (Z : Finset (Finset V)) :
    (replica k Z f).card = (forbidden k Z).card :=
  card_image_of_injective _ (copy_inj hf)

theorem replica_models [Fintype V] (hZ : Uniform k (fun U => U ∈ Z)) :
    models (replica k Z id) = Z := by
  ext T
  rw [mem_models]
  constructor
  · intro h
    apply (hZ T).mpr
    intro U hu he
    by_contra hn
    obtain ⟨m,hm,hh⟩ := h _ (mem_image_of_mem (copyClause id)
      (mem_forbidden.mpr ⟨he,hn⟩))
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    simp [bits,hu hv] at hh
  intro h C hc
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hc
  have hn : ¬ U ⊆ T := fun hs => (mem_forbidden.mp hu).2 (hZ.mono hs h)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  exact ⟨(v,true),mem_image_of_mem (fun v => (id v,true)) hv,by simp [bits,hv']⟩

theorem legal_short (hZ : Uniform k (fun U => U ∈ Z)) (h : U ∉ Z) : k ≤ U.card := by
  by_contra! hu
  apply h
  apply (hZ U).mpr
  intro B hb he
  have := card_le_card hb
  omega

theorem alt_count [Fintype V] (hZ : Uniform k (fun U => U ∈ Z)) (hf : Function.Injective f)
    (g : Clause Y → Finset V) (hg : ∀ C, copyClause f (g C) ⊆ C) (F : CNF Y) :
    (relevant k Z (F.image g)).card ≤ (alternatives k Z f F).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f:=g))
  intro U hu
  obtain ⟨hu,hh⟩ := mem_filter.mp hu
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hu
  refine mem_image_of_mem g (mem_filter.mpr ⟨hC,or_iff_not_imp_left.mpr fun hc => ?_⟩)
  have h := card_le_card (hg C)
  rw [copy_size hf] at h
  have h₀ := hh.resolve_left (by omega)
  have he := legal_short hZ h₀
  have h₁ : copyClause f (g C) = C := eq_of_subset_of_card_le (hg C) (by rw [copy_size hf]; omega)
  exact mem_image.mpr ⟨g C,mem_forbidden.mpr ⟨by omega,h₀⟩,h₁⟩

theorem exact_alt [Fintype V] {F : CNF Y} (hw : Width F k) (Z : Finset (Finset V)) (f : V → Y) :
    alternatives k Z f F = F ∩ replica k Z f := by
  ext C
  rw [alternatives,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,h.2.resolve_left (not_lt.mpr (hw C h.1))⟩,fun h => ⟨h.1,Or.inr h.2⟩⟩

end
end Robust.Explicit
