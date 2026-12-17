import AxisOld

/-!
# Degrees, codegrees and incidence counts on the whole board
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


def above (S : Finset (Board I B)) := (family I B).filter (S ⊆ ·)

theorem centered (x : Board I B) :
    above {x} = univ.biUnion (fun i => (labels (x i)).image (edge x i)) := by
  ext E
  rw [above,mem_filter,singleton_subset_iff]
  constructor
  · rintro ⟨hE,hx⟩
    obtain ⟨y,i,a,rfl⟩ := in_all.mp hE
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨a,(edge_mem.mp hx).2,(center hx a).symm⟩⟩
  · intro h
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨edge_in ..,edge_mem.mpr ⟨fun _ _ => rfl,ha⟩⟩

theorem on_point (hk : 3 ≤ Fintype.card B) (x : Board I B) :
    (above {x}).card = 2 * Fintype.card I := by
  rw [centered,card_biUnion]
  · simp_rw [card_image_of_injective _ (distinguish hk _ _),labels_two]
    simp [mul_comm]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro E hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,hb⟩ := mem_image.mp hj
    exact hij (recog hk hb.symm).1

theorem on_pair (hs : 1 < S.card) : (above S).card ≤ 2 := by
  rcases (above S).eq_empty_or_nonempty with h|⟨E,he⟩
  · simp [h]
  obtain ⟨he,hsE⟩ := mem_filter.mp he
  obtain ⟨x,i,a,rfl⟩ := in_all.mp he
  obtain ⟨y,hy⟩ := card_pos.mp (lt_trans Nat.one_pos hs)
  have ht : above S ⊆ (labels (y i)).image (edge x i) := by
    intro F hf
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    obtain ⟨b,rfl⟩ := align hf (hs.trans_le (card_le_card (subset_inter hsE hf')))
    exact mem_image.mpr ⟨b,(edge_mem.mp (hf' hy)).2,rfl⟩
  exact (card_le_card ht).trans (card_image_le.trans (labels_two _).le)

theorem on_three (hs : 2 < S.card) : (above S).card ≤ 1 := by
  by_contra! h
  obtain ⟨E,he,F,hf,hne⟩ := one_lt_card.mp h
  obtain ⟨he,he'⟩ := mem_filter.mp he
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  exact hs.not_ge ((card_le_card (subset_inter he' hf')).trans (cap he hf hne))

theorem incidence (hk : 3 ≤ Fintype.card B) :
    (family I B).card * (2 * (Fintype.card B-1)) =
      (univ : Finset (Board I B)).card * (2*Fintype.card I) := by
  have he (E) (he : E ∈ family I B) :
      (∑ x : Board I B, if x ∈ E then 1 else 0 : ℕ) = 2*(Fintype.card B-1) := by
    simpa [←sum_filter] using uniform he
  have hx (x : Board I B) (_ : x ∈ (univ : Finset (Board I B))) :
      (∑ E ∈ family I B, if x ∈ E then 1 else 0 : ℕ) = 2*Fintype.card I := by
    simpa [above,←sum_filter] using on_point hk x
  have h := sum_congr rfl he
  rw [sum_comm,sum_congr rfl hx] at h
  simpa using h.symm

end
end Flagship.Containers.Routing.Cross.Axis
