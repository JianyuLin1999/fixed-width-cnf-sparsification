import HullGap

/-!
# The generator-by-generator cost lower bound in the private-vertex example
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}

namespace Private
variable {s : ℕ}


def uses (D : Finset (Vtx s)) := univ.filter (fun j : J s => D ⊆ triple j)

theorem capacity {D : Finset (Vtx s)} (hs : 1 ≤ s) (hd : D.Nonempty)
    (hu : ∃ E ∈ family s, D ⊆ E) : (uses D).card * fee s^3 ≤ fee s^D.card := by
  obtain ⟨E,hE,h⟩ := hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hE
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : 0 < (s:ℝ) := by linarith
  have hp : 0 < fee s := by unfold fee;positivity
  have hp' : fee s ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hs')
  have hc := (card_le_card h).trans_eq (triple_card j)
  by_cases ht : tip j ∈ D
  · have h₁ : uses D ⊆ {j} := by
      intro i hi
      exact mem_singleton.mpr ((tip_in j i).mp ((mem_filter.mp hi).2 ht)).symm
    have h₂ : ((uses D).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card h₁).trans_eq (card_singleton _)
    exact (mul_le_of_le_one_left (by positivity) h₂).trans (pow_le_pow_of_le_one hp.le hp' hc)
  have him : D ⊆ pair j.1 := fun v hv =>
    (mem_insert.mp (h hv)).resolve_left fun h => ht (h ▸ hv)
  rcases eq_or_ne D.card 1 with he|he
  · have he' : ((uses D).card:ℝ) ≤ (s:ℝ)^11 := by
      have h₂ := card_le_card (show uses D ⊆ univ from subset_univ _)
      have hj : (univ : Finset (J s)).card = s^11 := by
        rw [←card_image_of_injective _ triple_inj]; exact triple_count _
      rw [hj] at h₂
      exact_mod_cast h₂
    refine (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ fee s^3)).trans ?_
    rw [he,pow_one,fee]
    field_simp
    linarith
  have h' : D = pair j.1 := eq_of_subset_of_card_le him
    (by rw [pair_card];have := hd.card_pos;omega)
  have h₁ : uses D ⊆ ({j.1} : Finset (I s)) ×ˢ univ := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have h₂ : pair j.1 ⊆ pair i.1 := by
      rw [h'] at hh
      intro u hu
      refine (mem_insert.mp (hh hu)).resolve_left ?_
      exact fun h => by rw [h] at hu; simp [tip,pair] at hu
    have h₃ := pair_inj (eq_of_subset_of_card_le h₂ (by rw [pair_card,pair_card]))
    exact mem_product.mpr ⟨mem_singleton.mpr h₃.symm,mem_univ _⟩
  have h₂ : ((uses D).card:ℝ) ≤ (s:ℝ)^5 := by
    have h₃ := card_le_card h₁
    rw [card_product,card_singleton,one_mul,card_univ,Fintype.card_fin] at h₃
    exact_mod_cast h₃
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ fee s^3)).trans ?_
  rw [h',pair_card,fee]
  field_simp
  linarith

theorem exact_price {A : Graph (Vtx s)} (hs : 1 ≤ s) (ha : Covers A (family s)) :
    price (fun _ => fee s) (family s) ≤ price (fun _ => fee s) A := by
  have hv : univ ⊆ A.biUnion uses := by
    intro j _
    obtain ⟨D,hd,h⟩ := ha.1 (triple j) (mem_image_of_mem _ (mem_univ _))
    exact mem_biUnion.mpr ⟨D,hd,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc := (card_le_card hv).trans card_biUnion_le
  have he : (univ : Finset (J s)).card = s^11 := by
    rw [←card_image_of_injective _ triple_inj]
    exact triple_count _
  rw [he] at hc
  have hp : 0 ≤ fee s := by unfold fee;positivity
  rw [cost]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (s:ℝ)^11 ≤ (↑(∑ E ∈ A, (uses E).card) : ℝ) by exact_mod_cast hc)
    (by positivity : 0 ≤ fee s^3)) ?_
  rw [Nat.cast_sum,sum_mul,price]
  refine sum_le_sum fun E hE => ?_
  rw [prod_const]
  exact capacity hs (ha.2 E hE).1 (ha.2 E hE).2


end Private

end Growth
end
end Flagship.Containers.Fragments
