import KeepMoreLeaves

/-!
# For at least four vertices a maximizing centre has minimum insertion weight
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem factor_insert (hs : 2 ≤ S.card) (hq : ∀ v, 0 < q v) (hu : u ∉ S) (hv : v ∉ S) :
    leafFactor q (insert u S) < leafFactor q (insert v S) ↔ q u < q v := by
  have h := leaf_strict hq (ssubset_insert hu) hs
  have ha := elementary_pos hq hs
  have h₁ := elementary_pos hq (show 2 ≤ (insert u S).card by rw [card_insert_of_notMem hu]; omega)
  have h₂ := elementary_pos hq (show 2 ≤ (insert v S).card by rw [card_insert_of_notMem hv]; omega)
  rw [leafFactor,leafFactor,div_lt_div_iff₀ ha h₁,tail_insert hu,elementary_insert q hu 1] at h
  rw [leafFactor,leafFactor,div_lt_div_iff₀ h₁ h₂,tail_insert hu,tail_insert hv,
    elementary_insert q hu 1,elementary_insert q hv 1]
  have hm : tail (fun _ => True) q S * elementary q S 1 < addend q S * elementary q S 2 := by
    apply lt_of_mul_lt_mul_left _ (hq u).le
    linarith only [h]
  constructor
  · intro hlt
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hm).le
    linarith only [hlt]
  intro hlt
  linarith only [mul_lt_mul_of_pos_left hlt (sub_pos.mpr hm)]

theorem compare_centres (hn : 4 ≤ W.card) (hq : ∀ v, 0 < q v) (hu : u ∈ W) (hv : v ∈ W) :
    leafFactor q (W.erase u) < leafFactor q (W.erase v) ↔ q v < q u := by
  by_cases h : u = v
  · simp [h]
  let S := (W.erase u).erase v
  have hm : v ∈ W.erase u := mem_erase.mpr ⟨Ne.symm h,hv⟩
  have hs : 2 ≤ S.card := by dsimp [S]; rw [card_erase_of_mem hm,card_erase_of_mem hu]; omega
  have hu' : u ∉ S := fun h' => (mem_erase.mp (mem_erase.mp h').2).1 rfl
  have hh := factor_insert hs hq (notMem_erase v (W.erase u)) hu'
  have he : insert u S = W.erase v := by
    dsimp [S]
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨h,hu⟩)]
  rw [insert_erase hm,he] at hh
  exact hh

end
end Flagship.Containers.Routing.Persistence
