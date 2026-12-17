import RootFar

/-!
# Injective placements with a specified set of possible roots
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

def places (W : Finset (Fin n)) (o : Fin n) (U T : Finset (Fin n)) :=
  (univ : Finset (Fin n → Fin n)).filter fun f => Set.InjOn f W ∧ f o ∈ U ∧
    (∀ v ∈ W, v ≠ o → f v ∈ T) ∧ ∀ v ∉ W, f v = o

theorem places_loc (W : Finset (Fin n)) (o : Fin n) (U T : Finset (Fin n)) :
    localized W (places W o U T) := by
  intro f hf g hg he
  funext v
  by_cases hv : v ∈ W
  · exact he v hv
  exact ((mem_filter.mp hf).2.2.2.2 v hv).trans ((mem_filter.mp hg).2.2.2.2 v hv).symm

theorem place_extend (hv : v ∉ W) (ho : o ∈ W)
    (hf : e ∈ places W o U T) (ht : t' ∈ T \ W.image e) :
    update e v t' ∈ places (insert v W) o U T := by
  have he : ∀ u ∈ W, update e v t' u = e u :=
    fun u hu => update_of_ne (fun h : u = v => hv (h ▸ hu)) _ _
  obtain ⟨hi,hu,hk,hd⟩ := (mem_filter.mp hf).2
  refine mem_filter.mpr ⟨mem_univ _,?_,(he _ ho).symm ▸ hu,?_,?_⟩
  · rw [coe_insert,Set.injOn_insert (show v ∉ (W : Set (Fin n)) from hv)]
    refine ⟨fun i hi' j hj h => hi hi' hj ((he _ hi').symm.trans (h.trans (he _ hj))),?_⟩
    rintro ⟨x,hx,h⟩
    rw [he _ hx,update_self] at h
    exact (mem_sdiff.mp ht).2 (mem_image.mpr ⟨x,hx,h⟩)
  · intro x hx h
    rcases mem_insert.mp hx with rfl|hx
    · rw [update_self];exact (mem_sdiff.mp ht).1
    rw [he _ hx];exact hk _ hx h
  intro x hx
  rw [update_of_ne (fun h => hx (mem_insert.mpr (.inl h)))]
  exact hd _ (fun h => hx (mem_insert_of_mem h))

theorem places_step (hv : v ∉ W) (ho : o ∈ W) (ht : M+W.card ≤ T.card) (U : Finset (Fin n)) :
    (places W o U T).card * M ≤ (places (insert v W) o U T).card := by
  let t := fun (f : Fin n → Fin n) => (T \ W.image f).image (fun x => update f v x)
  have hh : (places W o U T).biUnion t ⊆ places (insert v W) o U T := by
    intro g hg
    obtain ⟨f,hf,hg⟩ := mem_biUnion.mp hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact place_extend hv ho hf hx
  have hd : Set.PairwiseDisjoint (↑(places W o U T)) t := by
    intro f hf g hg hfg
    refine disjoint_left.mpr fun j hj hk => hfg (places_loc W o U T f hf g hg ?_)
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    obtain ⟨y,_,he⟩ := mem_image.mp hk
    intro u hu
    have hu' : u ≠ v := fun h => hv (h ▸ hu)
    simpa [update_of_ne hu'] using congrFun he.symm u
  have he := card_le_card hh
  rw [card_biUnion hd] at he
  have hu (f) (_ : f ∈ places W o U T) : M ≤ (t f).card := by
    have hi : Injective (fun x => update f v x) :=
      fun x y h => by simpa using congrFun h v
    rw [show t f = _ from rfl,card_image_of_injective _ hi]
    exact le_trans (by have := card_image_le (f:=f) (s:=W); omega) (le_card_sdiff _ _)
  simpa [smul_eq_mul] using (sum_le_sum hu).trans he

end
end Flagship.Containers.Routing.Universality.Pivot
