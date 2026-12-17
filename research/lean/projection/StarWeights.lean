import StarRule
import DeviceBounds

/-!
# Occupation weights for the proper subsets of one slot
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


def norm (k g : ℕ) := ((partials k g).card:ℝ)

theorem norm_pos (hk : 0 < k) (g : ℕ) : 0 < norm k g := by
  have h := partials_card k g
  have h' := Nat.pow_lt_pow_left (show g < g + 1 by omega) hk.ne'
  unfold norm
  exact_mod_cast (by omega : 0 < (partials k g).card)

def pay (g : ℕ) (B : Finset (Fin k)) := (g:ℝ)^B.card / norm k g

def legal (g : ℕ) (B : Finset (Fin k)) := if B = univ then 0 else pay g B

def floorMass (k : ℕ) := (1:ℝ)/(k*2^k)

theorem pay_nn (g : ℕ) (B : Finset (Fin k)) : 0 ≤ pay g B := by
  unfold pay norm
  positivity

theorem legal_nn (g : ℕ) (B : Finset (Fin k)) : 0 ≤ legal g B := by
  unfold legal
  split
  · exact le_rfl
  exact pay_nn _ _

theorem legal_le (g : ℕ) (B : Finset (Fin k)) : legal g B ≤ pay g B := by
  unfold legal
  split
  · exact pay_nn _ _
  exact le_rfl

theorem legal_total (hk : 0 < k) (g : ℕ) : ∑ B : Finset (Fin k), legal g B = 1 := by
  have h := prod_one_add (f:=fun _ : Fin k => (g:ℝ)) univ
  simp only [prod_const,powerset_univ,card_univ,Fintype.card_fin] at h
  have e : norm k g + (g:ℝ)^k = (1+(g:ℝ))^k := by
    rw [norm,add_comm 1]
    exact_mod_cast partials_card k g
  have hn := norm_pos hk g
  have hh : (∑ B : Finset (Fin k), pay g B) = 1 + pay g (univ : Finset (Fin k)) := by
    simp only [pay,← sum_div,← h,card_univ,Fintype.card_fin,← e,add_div,div_self hn.ne']
  rw [← add_sum_erase _ _ (mem_univ univ)] at hh ⊢
  simp only [legal,ite_true,zero_add]
  rw [sum_congr rfl (g:=pay g) (fun B hB => if_neg (mem_erase.mp hB).1)]
  linarith

theorem min_pay (hk : 0 < k) (hg : 1 ≤ g) :
    floorMass k ≤ (g:ℝ)^(k-1)/norm k g := by
  have he : norm k g ≤ (k:ℝ)*2^k*(g:ℝ)^(k-1) := by
    unfold norm
    exact_mod_cast part_count hg k
  rw [floorMass,div_le_div_iff₀ (by positivity) (norm_pos hk _)]
  linarith

theorem min_legal (hk : 0 < k) (hg : 1 ≤ g) (B)
    (hb : B ∈ maximalProper (Fin k)) : floorMass k ≤ legal g B := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  have hn : (univ : Finset (Fin k)).erase a ≠ univ := fun he =>
    notMem_erase a _ (he.symm ▸ mem_univ a)
  simpa only [legal,if_neg hn,pay,card_erase_of_mem (mem_univ a),card_univ,
    Fintype.card_fin] using min_pay hk hg

theorem full_value (hk : 0 < k) (hg : 1 ≤ g) :
    (g:ℝ)*floorMass k ≤ pay g (univ : Finset (Fin k)) := by
  have h := mul_le_mul_of_nonneg_left (min_pay hk hg) (Nat.cast_nonneg (α:=ℝ) g)
  rw [← mul_div_assoc,← pow_succ',Nat.sub_add_cancel hk] at h
  simpa only [pay,card_univ,Fintype.card_fin] using h

theorem two_letters (hk : 2 ≤ k) :
    ∃ a ∈ maximalProper (Fin k), ∃ b ∈ maximalProper (Fin k), a ≠ b := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hn : i ≠ j := by simp [i,j]
  exact ⟨_,mem_image_of_mem _ (mem_univ i),_,mem_image_of_mem _ (mem_univ j),
    fun he => notMem_erase i univ (he.symm ▸ mem_erase.mpr ⟨hn,mem_univ i⟩)⟩

end
end Robust.Explicit
