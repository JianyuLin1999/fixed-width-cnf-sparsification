import VaryInsert

/-!
# Transferring a decreasing test to the density with extra points forced
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem avg_shrink [DecidableEq V] (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : Decreases W h) (hx : X ⊆ W) (hi : i ∈ W) (hn : i ∉ X) :
    avg (insert i X) a h ≤ avg X a h := by
  have hh : avg X a (fun Y => h (insert i Y)) ≤ avg X a h :=
    avg_le ha ha' fun Y hy => hd.2 Y _ (subset_insert i Y)
      (insert_subset_iff.mpr ⟨hi,hy.trans hx⟩)
  rw [avg_insert hn]
  nlinarith

theorem Decreases.avg (hd : Decreases W h) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Decreases W (fun X => Erasure.avg X a h) := by
  classical
  refine ⟨fun X hx => avg_nn ha ha' (fun Y hy => hd.1 _ (hy.trans hx)),?_⟩
  intro X Y hxy hy
  have hX := hxy.trans hy
  have hh : ∀ S ⊆ W, Erasure.avg (S ∪ X) a h ≤ Erasure.avg X a h := by
    intro S hs
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      obtain ⟨hi,hS⟩ := insert_subset_iff.mp hs
      rw [insert_union]
      by_cases hm : v ∈ S ∪ X
      · rw [insert_eq_of_mem hm]; exact ih hS
      exact (avg_shrink ha ha' hd (union_subset hS hX) hi hm).trans (ih hS)
  simpa only [union_eq_left.mpr hxy] using hh Y hy

variable [DecidableEq V]

theorem Chosen.cancel (ht : Chosen W P p K f) (hs : S ⊆ W) (hx : X ⊆ W) :
    f X * (f (S ∪ X) / f X) = f (S ∪ X) := by
  rcases (ht.prob.nn _ hx).eq_or_lt with he|he
  · have hh := (ht.prob.nn _ (union_subset hs hx)).antisymm
      ((ht.union_le hs hx).trans he.ge)
    simp [←hh]
  exact mul_div_cancel₀ _ he.ne'

theorem Chosen.shift (ht : Chosen W P p K f) (hs : S ∈ K) (hh : Decreases W h) :
    ((1:ℝ)/16)^(4*S.card) * ex W p f h ≤ ex W p (fun X => f (S ∪ X))
      (fun X => avg X (retain eighth) h) := by
  let g := fun X => f (S ∪ X)/f X
  have hw := ht.ideal.ground hs
  have he : ex W p f g = avg W p (fun X => f (S ∪ X)) :=
    avg_congr (fun X hx => ht.cancel hw hx) p
  have hg : ∀ X ⊆ W, 0 < f X → 0 ≤ g X ∧ g X ≤ 1 :=
    fun X hx hp => ⟨div_nonneg (ht.prob.nn _ (union_subset hw hx)) hp.le,
      (div_le_one hp).mpr (ht.union_le hw hx)⟩
  have hb := transfer ht.prob e_pos e_lt ht.contract hh hg
  rw [he] at hb
  have hl := pow_le_pow_left₀ (sq_nonneg _) (ht.insert_lower hs) 2
  rw [←pow_mul,←pow_mul,show S.card*(2*2)=4*S.card by omega] at hl
  refine (mul_le_mul_of_nonneg_right hl
    (ht.prob.lower (h:=h) (fun _ hx _ => hh.1 _ hx))).trans (hb.trans_eq ?_)
  refine avg_congr (fun X hx => ?_) p
  dsimp only [g]
  rw [←mul_assoc,ht.cancel hw hx]

end
end Flagship.Containers.Routing.Erasure
