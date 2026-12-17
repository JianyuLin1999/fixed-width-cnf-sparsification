import RootCount
import CountMoment

/-!
# Charging a fibre with a prescribed set of old edges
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

def used (C F : Host n) (e : Fin n → Fin n) := C.filter (fun E => E.image e ∈ F)

theorem used_inter (C F : Host n) (e : Fin n → Fin n) :
    pushGraph (used C F e) e = pushGraph C e ∩ F := by
  ext T
  constructor
  · intro ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  intro ht
  obtain ⟨hi,ht⟩ := mem_inter.mp ht
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hu,ht⟩,rfl⟩

theorem used_size (hi : Set.InjOn e W) (hv : vertices C ⊆ W) (F : Host n) :
    (pushGraph C e \ F).card + (used C F e).card = C.card := by
  have ht : vertices (used C F e) ⊆ W :=
    (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)).trans hv
  rw [←push_card hi ht,used_inter,card_sdiff_add_card_inter, push_card hi hv]

theorem used_on (hi : Set.InjOn e W) (hv : vertices C ⊆ W) (hc : C ⊆ pairs n)
    (F : Host n) : (vertices (used C F e)).image e ⊆ vertices (F ∩ pairs n) := by
  rw [←push_vertices,used_inter]
  exact biUnion_subset_biUnion_of_subset_left id
    (subset_inter inter_subset_right (inter_subset_left.trans (push_simple hi hv hc)))

def shapeMass (W : Finset (Fin n)) (C : Host n) (p : ℝ) := (n:ℝ)^W.card * p^C.card

theorem shapeMass_pos (hn : 0 < n) (hp : 0 < p) (W : Finset (Fin n)) (C : Host n) :
    0 < shapeMass W C p := by unfold shapeMass; positivity

theorem fibre_sum (z : ℝ) (hp : 0 < p) (o : Fin n)
    (hw : W.card ≤ K) (hv : vertices C ⊆ W) (hc : C ⊆ pairs n)
    (hr : localized W R) (hi : ∀ f ∈ R, Set.InjOn f W)
    (hx : X ⊆ W) (hy : ∀ f ∈ R, X.image f ⊆ Y)
    (hu : ∀ f ∈ R, used C F f = A)
    (ht : 2*F.card+Y.card < M) (ha : A ⊆ C) (hb : z ≤ shapeMass (vertices A ∪ X) A p) :
    z * (∑ f ∈ R, p^(pushGraph C f \ F).card) ≤ (M:ℝ)^K * shapeMass W C p := by
  let S := vertices A ∪ X
  let T := vertices (F ∩ pairs n) ∪ Y
  have hs : S ⊆ W := union_subset ((biUnion_subset_biUnion_of_subset_left id ha).trans hv) hx
  have ht' : T.card ≤ M := (card_union_le ..).trans ((Nat.add_le_add_right
    ((vertex_bound (inter_subset_right (s₁:=F))).trans (Nat.mul_le_mul_left _
      (card_le_card inter_subset_left))) _).trans ht.le)
  have hf (f) (h : f ∈ R) : ∀ v ∈ S, f v ∈ T := by
    intro v hv'
    rcases mem_union.mp hv' with h'|h'
    · rw [←hu f h] at h'
      exact mem_union_left _ (used_on (hi _ h) hv hc F (mem_image_of_mem _ h'))
    exact mem_union_right _ (hy _ h (mem_image_of_mem _ h'))
  have hk : (R.card:ℝ)*n^S.card ≤ (M:ℝ)^K*n^W.card := by
    exact_mod_cast hr.regions o hs hf ht' hw (by omega)
  rw [Finset.mul_sum]
  have hu' (f) (h : f ∈ R) : z * p^(pushGraph C f \ F).card ≤ (n:ℝ)^S.card * p^C.card := by
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le _)).trans ?_
    have he := used_size (hi _ h) hv F
    rw [hu _ h,add_comm] at he
    unfold shapeMass
    rw [mul_assoc,←pow_add,he]
  refine (sum_le_sum hu').trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc,shapeMass,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le _)

end
end Flagship.Containers.Routing.Universality.Pivot
