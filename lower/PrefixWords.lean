import BlockOptions
import PrefixEntropy

/-! Convert the number of available next letters into the cardinality bound for words. -/
namespace Phase3.PrefixWords
open BlockOptions
open scoped Classical

private def key {t : ℕ} {A : Type*} (π : Order t) (r : ℕ) (w : Word t A) : Fin t → Option A :=
  fun j => if (π j).val < r then some (w j) else none

private theorem key_eq {t : ℕ} {A : Type*} {π : Order t} {r : ℕ} {v w : Word t A} :
    key π r v = key π r w ↔ ∀ j, (π j).val < r → v j = w j := by
  constructor
  · intro h j hj
    simpa [key, hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : (π j).val < r <;> simp [key, hj, h]

private noncomputable def fiber {t : ℕ} {A : Type*} (S : Finset (Word t A)) (π : Order t)
    (r : ℕ) (w : Word t A) := S.filter fun v => key π r v = key π r w

private theorem next_fiber {t : ℕ} {A : Type*} (S : Finset (Word t A)) (π : Order t)
    (i : Fin t) (w : Word t A) : fiber S π ((π i).val+1) w =
      (fiber S π (π i).val w).filter fun v => v i = w i := by
  ext v
  simp only [fiber, Finset.mem_filter, key_eq]
  constructor
  · rintro ⟨hv,h⟩
    exact ⟨⟨hv,fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hv,h⟩,hi⟩
    refine ⟨hv,fun j hj => ?_⟩
    by_cases he : (π j).val = (π i).val
    · simpa [π.injective (Fin.ext he)] using hi
    · exact h j (by omega)

private theorem labels_eq {t : ℕ} {A : Type*} [Fintype A] (S : Finset (Word t A))
    (π : Order t) (i : Fin t) (w : Word t A) : options S w π i =
      (fiber S π (π i).val w).image (fun v => v i) := by
  ext a
  simp only [options, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fiber, key_eq]
  constructor
  · rintro ⟨v,hv,ha,h⟩
    exact ⟨v,⟨hv,h⟩,ha⟩
  · rintro ⟨v,⟨hv,h⟩,ha⟩
    exact ⟨v,hv,ha,h⟩

/-- In a parent fiber of size m, each nonempty child of size c contributes c·(m/c) = m. -/
private theorem row {X A : Type*} (u : Finset X) (val : X → A) :
    (∑ w ∈ u, (u.card:ℝ)/((u.filter fun v => val v = val w).card:ℝ)) =
      ∑ _w ∈ u, ((u.image val).card:ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun w (hw : w ∈ u) => Finset.mem_image_of_mem val hw)]
  calc
    _ = ∑ _a ∈ u.image val, (u.card:ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      let cell := u.filter fun v => val v = a
      obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp ha
      have pos : 0 < cell.card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw,eq⟩⟩
      calc
        _ = ∑ _x ∈ cell, (u.card:ℝ)/(cell.card:ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = u.card := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h : (cell.card:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
          field_simp
    _ = _ := by simp [mul_comm]

private theorem ratios_eq {t : ℕ} {A : Type*} [Fintype A] (S : Finset (Word t A))
    (π : Order t) (i : Fin t) :
    (∑ w ∈ S, ((fiber S π (π i).val w).card:ℝ)/((fiber S π ((π i).val+1) w).card:ℝ)) =
      ∑ w ∈ S, ((options S w π i).card:ℝ) := by
  let k := key (A:=A) π (π i).val
  have maps := fun w (hw : w ∈ S) => Finset.mem_image_of_mem k hw
  rw [← Finset.sum_fiberwise_of_maps_to maps, ← Finset.sum_fiberwise_of_maps_to maps (fun w => ((options S w π i).card:ℝ))]
  apply Finset.sum_congr rfl
  intro p _
  let u := S.filter fun v => k v = p
  have same (w) (hw : w ∈ u) : fiber S π (π i).val w = u := by
    have hh : k w = p := (Finset.mem_filter.mp hw).2
    change S.filter (fun v => k v = k w) = _
    rw [hh]
  calc
    _ = ∑ w ∈ u, (u.card:ℝ)/((u.filter fun v => v i=w i).card:ℝ) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [next_fiber, same w hw]
    _ = ∑ _w ∈ u, ((u.image fun v => v i).card:ℝ) := row u _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [labels_eq, same w hw]

/-- A bound summed over coordinates suffices. An output may allow more
letters at some coordinates if it compensates at the others. -/
theorem count_of_total_options {t : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (S : Finset (Word t A)) (B : ℝ) (posB : 0 < B)
    (h : ∀ w ∈ S, (∑ i : Fin t, ∑ π : Order t, ((options S w π i).card : ℝ)) ≤
      (t : ℝ) * ((Fintype.card (Order t) : ℝ) * B)) : (S.card : ℝ) ≤ B^t := by
  classical
  by_cases empty : S.Nonempty
  · have : Nonempty (↥S) := empty.to_subtype
    let mass (q : Order t × ↥S) (r : ℕ) : ℝ := (fiber S q.1 r q.2.val).card
    apply PrefixEntropy.count_of_prefix_ratios t S.card B posB mass
    · intro q r _
      have pos : 0 < (fiber S q.1 r q.2.val).card :=
        Finset.card_pos.mpr ⟨q.2, Finset.mem_filter.mpr ⟨q.2.property,rfl⟩⟩
      change 0 < ((fiber S q.1 r q.2.val).card:ℝ)
      exact_mod_cast pos
    · intro q
      have eq : fiber S q.1 0 q.2.val = S := by ext w; simp [fiber, key_eq]
      simp [mass,eq]
    · intro q
      have eq : fiber S q.1 t q.2.val = {q.2.val} := by
        ext w
        simp only [fiber, Finset.mem_filter, Finset.mem_singleton, key_eq]
        constructor
        · rintro ⟨_, hh⟩
          exact funext fun j => hh j (q.1 j).isLt
        · rintro rfl
          exact ⟨q.2.property, fun _ _ => rfl⟩
      simp [mass, eq]
    · have byOrder (π : Order t) : (∑ w : ↥S, ∑ r ∈ Finset.range t, mass (π,w) r / mass (π,w) (r+1)) =
          ∑ i : Fin t, ∑ w ∈ S, ((options S w π i).card:ℝ) := by
        let ratio (w : Word t A) (r : ℕ) :=
          ((fiber S π r w).card:ℝ)/((fiber S π (r+1) w).card:ℝ)
        calc
          _ = ∑ w ∈ S, ∑ r ∈ Finset.range t, ratio w r :=
            Finset.sum_attach S (fun w => ∑ r ∈ Finset.range t, ratio w r)
          _ = ∑ w ∈ S, ∑ r : Fin t, ratio w r := by simp_rw [Fin.sum_univ_eq_sum_range]
          _ = ∑ r : Fin t, ∑ w ∈ S, ratio w r := Finset.sum_comm
          _ = ∑ r : Fin t, ∑ w ∈ S, ((options S w π (π.symm r)).card:ℝ) := by
            apply Finset.sum_congr rfl
            intro r _
            simpa [ratio] using ratios_eq S π (π.symm r)
          _ = _ := π.symm.sum_comp (fun i => ∑ w ∈ S, ((options S w π i).card:ℝ))
      rw [Fintype.sum_prod_type]
      simp_rw [byOrder]
      calc
        _ = ∑ i : Fin t, ∑ w ∈ S, ∑ π : Order t, ((options S w π i).card:ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = ∑ w ∈ S, ∑ i : Fin t, ∑ π : Order t, ((options S w π i).card : ℝ) :=
          Finset.sum_comm
        _ ≤ ∑ _w ∈ S, (t : ℝ) * ((Fintype.card (Order t) : ℝ) * B) :=
          Finset.sum_le_sum h
        _ = _ := by simp; ring
  · have zero := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [zero, pow_nonneg posB.le]

/-- The uniform per-coordinate hypothesis is a special case of the total bound. -/
theorem count_of_options {t : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (S : Finset (Word t A)) (B : ℝ) (posB : 0 < B)
    (h : ∀ w ∈ S, ∀ i : Fin t, (∑ π : Order t, ((options S w π i).card : ℝ)) ≤
      (Fintype.card (Order t) : ℝ) * B) : (S.card : ℝ) ≤ B^t := by
  apply count_of_total_options S B posB
  intro w hw
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h w hw i))

#print axioms count_of_options
end Phase3.PrefixWords
