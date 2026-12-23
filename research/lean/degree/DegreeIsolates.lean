import DegreeDensity
import TreeWindow

/-!
# Padding the ambient set and counting labelled transversals
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W U : Finset V}
variable {m k : ℕ} {p x δ : ℝ}

theorem pad (hb : Based H W) (hw : W ⊆ U) (p : ℝ) :
    coin U p (okay H) = coin W p (okay H) := by
  suffices ∀ S : Finset V, coin (S ∪ W) p (okay H) = coin W p (okay H) by
    simpa only [union_eq_left.mpr hw] using this U
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [insert_union]
    by_cases h : v ∈ S ∪ W
    · rwa [insert_eq_of_mem h]
    have he : (fun X => okay H (insert v X)) = okay H := by
      funext X
      unfold okay
      have hg : Legal H (insert v X) ↔ Legal H X := by
        refine ⟨fun z => z.mono (subset_insert _ _),?_⟩
        intro z E hE hs
        refine z E hE ?_
        intro u hu
        exact (mem_insert.mp (hs hu)).resolve_left fun e =>
          h (mem_union_right _ (e ▸ (hb E hE).2 hu))
      simp only [hg]
    rw [coin_insert h,he,ih]
    ring

theorem count_transversals [Fintype V] (hm : 0 < m) (W : Finset V) :
    (blow {W} m).card = m ^ W.card := by
  let f := fun (a : (v : ↥W) → Fin m) (v : V) =>
    if h : v ∈ W then a ⟨v,h⟩ else ⟨0,hm⟩
  have hi : Injective (fun a => copy W (f a)) := by
    intro a b e
    funext v
    have h : (v.val,f a v.val) ∈ copy W (f b) :=
      by
        change copy W (f a) = copy W (f b) at e
        rw [←e]
        exact in_copy.mpr ⟨v.property,rfl⟩
    simpa [f] using (in_copy.mp h).2.symm
  have he : blow {W} m = univ.image (fun a => copy W (f a)) := by
    ext E
    constructor
    · intro h
      obtain ⟨T,hT,a,rfl⟩ := in_blow.mp h
      rw [mem_singleton.mp hT]
      refine mem_image.mpr ⟨fun v => a v.val,mem_univ _,?_⟩
      exact image_congr fun v hv => by change v ∈ W at hv; simp [f,hv]
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact in_blow.mpr ⟨W,mem_singleton_self _,_,rfl⟩
  rw [he,card_image_of_injective _ hi,card_univ]
  simp

end
end Flagship.Containers.Routing.Degree
