import ShadowRoute

/-!
# Odds accounting for a fixed endpoint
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

def cost (p q : ℝ) (u : Finset V × Finset V) := p^u.1.card * q^u.2.card

theorem recover (h : (Among A L u).Nonempty) :
    u = ((pass A L u).1 \ mark A L u, (pass A L u).2 ∪ mark A L u) := by
  refine Prod.ext ?_ (sdiff_union_of_subset (token h)).symm
  ext v
  simp only [pass,mark,mem_union,mem_sdiff]
  tauto

theorem cost_mark (h : (Among A L u).Nonempty) (hp : 0 < p)  :
    cost p q u = cost p q (pass A L u) * (q / p)^(mark A L u).card := by
  have ce : (pass A L u).1 = u.1 ∪ mark A L u := union_sdiff_self_eq_union.symm
  have he : u.2.card = (pass A L u).2.card + (mark A L u).card :=
    (card_sdiff_add_card_eq_card (token h)).symm
  rw [cost,cost,ce,card_union_of_disjoint (show Disjoint u.1 (mark A L u) from disjoint_sdiff),
    he,pow_add,pow_add,div_pow]
  field_simp

theorem stationed (h : (Among A L u).Nonempty) :
    ∃ E ∈ A, E ⊆ (pass A L u).1 ∧ L E (pass A L u).1 :=
  ⟨take A L u, (take_mem h).1, subset_union_right, (take_mem h).2.2⟩

theorem fiber_cost (hd : Down L) (hp : 0 < p) (hq : 0 ≤ q)
    (U : Finset (Finset V × Finset V))
    (hh : ∀ u ∈ U, (Among A L u).Nonempty) (hz : ∀ u ∈ U, pass A L u = z) :
    ∑ u ∈ U, cost p q u ≤ cost p q z * (1 + q/p)^(take A L z).card := by
  have hs : U.image (mark A L) ⊆ (take A L z).powerset := by
    intro D hD
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hD
    rw [mem_powerset, ←hz u hu, pass_take hd (hh u hu)]
    exact sdiff_subset
  have he : Set.InjOn (mark A L) ↑U := by
    intro u hu v hv h
    have ee := recover (hh u hu)
    rw [hz u hu,h,←hz v hv] at ee
    exact ee.trans (recover (hh v hv)).symm
  rw [← cube_eval,mul_sum]
  calc
    _ = ∑ D ∈ U.image (mark A L), cost p q z * (q/p)^D.card := by
      rw [sum_image he]
      refine sum_congr rfl fun u hu => ?_
      rw [cost_mark (hh u hu) hp,hz u hu]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by unfold cost; positivity

end Shadow

end
end Flagship.Containers.Routing
